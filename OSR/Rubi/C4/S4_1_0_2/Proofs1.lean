module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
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
public import OSR.Rubi.C4.S4_1_6.Proofs2
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialCarry
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_0_2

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
       all_goals first | (apply _root_.OSR.Rubi.S4_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_0_2_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_4_1_0_2_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))))]
  substs := [("I1", (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)]
  priority := 19041
  description := "RUBI 4.1.0.2 #2"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:2" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#2"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem sineTan {K : Type} [NontriviallyNormedField K] [CharZero K] (I : Interp K)
    (dt : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (dtan : ∀ z, I.tanDefined z ↔ I.cos z≠0) (eqtan : ∀ z,I.tan z=I.sin z/I.cos z)
    (pyth : ∀ z, I.sin z^2+I.cos z^2=1) :
    AntiderivSubstHolds I "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result rule2_nondegenerate.integrals rule2_nondegenerate.substs := by
  apply chain rule2_nondegenerate.body (rule2_nondegenerate.integrals[0]!).2 (rule2_nondegenerate.substs[0]!).2
    (coefficient rule2_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rule2_nondegenerate.conditions[0]! ∈ rule2_nondegenerate.conditions by simp [rule2_nondegenerate])
  rnorm [rule2_nondegenerate, Cond.Holds, Defined, eval, im, i2] at g0
  have g1 := hc _ (show rule2_nondegenerate.conditions[1]! ∈ rule2_nondegenerate.conditions by simp [rule2_nondegenerate])
  rnorm [rule2_nondegenerate, Cond.Holds, Defined, eval, im, i2] at g1
  have g2 := hc _ (show rule2_nondegenerate.conditions[2]! ∈ rule2_nondegenerate.conditions by simp [rule2_nondegenerate])
  rnorm [rule2_nondegenerate, Cond.Holds, Defined, eval, im, i2] at g2
  have g3 := hc _ (show rule2_nondegenerate.conditions[3]! ∈ rule2_nondegenerate.conditions by simp [rule2_nondegenerate])
  rnorm [rule2_nondegenerate, Cond.Holds, Defined, eval, im, i2] at g3
  obtain ⟨m,hm⟩ := g0
  obtain ⟨n,hn⟩ := g1
  obtain ⟨j,hj⟩ := g2
  have em := (I.toInt?_eq _ _).mp hm
  have en := (I.toInt?_eq _ _).mp hn
  have ej := (I.toInt?_eq _ _).mp hj
  have parity : m+n=2*j+1 := by
    exact_mod_cast (show (m:K)+n=2*(j:K)+1 by rw [←em,←en,←ej]; ring)
  have ht := hF.self_of_nhds
  rnorm [rule2_nondegenerate, Defined, eval, im, i2, hm,hn,dtan] at ht
  let z := env "e"+env "f"*t
  let S := I.sin z
  let C := I.cos z
  have hC : C≠0 := by tauto
  have dS : m<0 → S≠0 := by tauto
  have dT : n<0 → S/C≠0 := by rw [←eqtan]; tauto
  obtain ⟨dj,powers⟩ := Toolkit.anglePower dS dT parity
  have eqs : 1+ -C^2=S^2 := by linear_combination -(pyth z)
  have nj : j<0 → ∀ᶠ u in 𝓝 C, 1+ -u^2 ≠ 0 := fun h =>
    (continuousAt_const.add (continuousAt_id.pow 2).neg).eventually_ne
      (show 1+ -C^2≠0 by rw [eqs]; exact pow_ne_zero _ (dj h))
  have nc : ∀ᶠ u in 𝓝 C, u≠0 := continuousAt_id.eventually_ne hC
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have du := (dt z).comp t dz
  rnorm [rule2_nondegenerate,coefficient,Defined,eval,im,i2,hn,hm,hj]
  refine ⟨g3, ⟨nj, fun _ => nc, nc.mono fun _ hz => zpow_ne_zero n hz⟩, _, du, ?_⟩
  rw [eqtan]
  change S^m*(S/C)^n = -((env "f")⁻¹*((1+ -C^2)^j*(C^n)⁻¹)*(-S*(env "f"*1)))
  rw [eqs,powers]
  field_simp [g3]

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real :=
  sineTan Interp.real Real.hasDerivAt_cos (fun _ => Iff.rfl)
    Real.tan_eq_sin_div_cos Real.sin_sq_add_cos_sq

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex :=
  sineTan Interp.complex Complex.hasDerivAt_cos (fun _ => Iff.rfl)
    Complex.tan_eq_sin_div_cos Complex.sin_sq_add_cos_sq

end

section
open OSR OSR.Calculus

def rule11_nondegenerate : CRule := { rule11 with
  id := rule11.id ++ "_nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "m")), (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule11_nondegenerate_real : rule11_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule11,rule11_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule11,rule11_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show rule11.conditions[0]! ∈ rule11_nondegenerate.conditions by simp [rule11,rule11_nondegenerate])
  norm_num [rule11,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show rule11.conditions[1]! ∈ rule11_nondegenerate.conditions by simp [rule11,rule11_nondegenerate])
  norm_num [rule11,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hscale := gs _ (show (.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0))) ∈ rule11_nondegenerate.conditions by simp [rule11,rule11_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule11_nondegenerate.conditions by simp [rule11,rule11_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have bnd0 : m < -1 := by rw [em] at bound0; exact_mod_cast bound0
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule11.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Real.sin (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule11,rule11_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.2.1 (by omega))
  have Breg (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) rule11.body)
      (neg : n-1<0) : (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    have hsin := right_ne_zero_of_mul (H.2.1 (by omega))
    have htan : Real.tan (env "e"+env "f"*v) ≠ 0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin H.1
    by_cases nn : n=0
    · exact mul_ne_zero (hscale.resolve_right (by rw [en,nn]; simp)) htan
    · exact H.2.2 (by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule11,rule11_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule11,rule11_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have bn := Breg v hv
    norm_num [rule11,rule11_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rule11.integrals[0]! ∈ rule11_nondegenerate.integrals by simp [rule11,rule11_nondegenerate])
    norm_num [rule11,rule11_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have sn := right_ne_zero_of_mul (pair.2.1 (by omega))
    have u : HasDerivAt (fun v => env "a"*Real.sin (env "e"+env "f"*v))
        ((env "a"*Real.sin (env "e"+env "f"*t))*(env "f"*Real.cos (env "e"+env "f"*t)/Real.sin (env "e"+env "f"*t))) t := by
      apply (phase.sin.const_mul _).congr_deriv
      field_simp
    have v : HasDerivAt (fun y => env "b"*Real.tan (env "e"+env "f"*y))
        ((env "b"*Real.tan (env "e"+env "f"*t))*(env "f"/(Real.sin (env "e"+env "f"*t)*Real.cos (env "e"+env "f"*t)))) t := by
      apply (((Real.hasDerivAt_tan pair.1).comp t phase).const_mul _).congr_deriv
      rw [Real.tan_eq_sin_div_cos]
      field_simp [pair.1,sn]
    have up := Lp45Elementary.powerSlope u (m+2) (fun _ => pair.2.1 (by omega))
    have vp := Lp45Elementary.powerSlope v (n+(-1)) (Breg t source.self_of_nhds)
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "a")^2*(env "f")*((env "m")+(env "n")+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "m")+2)*((env "a")^2*((env "m")+(env "n")+1))⁻¹))
    convert ans using 1
    · push_cast
      have stepm5 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) (m) (fun h => pair.2.1 (by omega))
      have stepm6 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) (m+(1)) (fun h => pair.2.1 (by omega))
      rw [show m+(1)+1=m+(2) by omega] at stepm6
      have stepn4 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-1)) (fun h => (Breg t source.self_of_nhds h))
      rw [show n+(-1)+1=n by omega] at stepn4
      simp only [stepn4,stepm6,stepm5]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rule21_nondegenerate : CRule := { rule21 with
  id := rule21.id ++ "_nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule21_nondegenerate_real : rule21_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule21,rule21_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule21,rule21_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show rule21.conditions[0]! ∈ rule21_nondegenerate.conditions by simp [rule21,rule21_nondegenerate])
  norm_num [rule21,Cond.Holds,Defined,eval,Interp.real] at bound0
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule21_nondegenerate.conditions by simp [rule21,rule21_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have bnd0 : n < -1 := by rw [en] at bound0; exact_mod_cast bound0
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule21.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Fn.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule21,rule21_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul (pair.2.2 (by omega))
  have hn1 : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule21,rule21_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule21,rule21_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule21,rule21_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rule21.integrals[0]! ∈ rule21_nondegenerate.integrals by simp [rule21,rule21_nondegenerate])
    norm_num [rule21,rule21_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Lp45Elementary.secSlope phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Lp45Elementary.powerSlope u m (fun h => pair.2.1 (by omega))
    have vp0 := OSR.Lp41ShiftedPower.next_deriv v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := ((up.mul vp).mul_const (((env "b")*(env "f")*((env "n")+1))⁻¹))
    have ans := explicit.add (slope.const_mul (-(((env "m")+(env "n")+1)*((env "b")^2*((env "n")+1))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have stepn5 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      have stepn6 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n+(1)) (fun h => pair.2.2 (by omega))
      rw [show n+(1)+1=n+(2) by omega] at stepn6
      simp only [stepn6,stepn5]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [Fn.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rule20_nondegenerate : CRule := { rule20 with
  id := rule20.id ++ "_nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "n")), (.or (.gt (.var "m") (.int 1)) (.eq (.var "m") (.int 1))), (.or (.gt (.var "m") (.int 1)) (.eq (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))))), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "f") (.int 0)] }

def rule22_nondegenerate : CRule := { rule22 with
  id := rule22.id ++ "_nondegenerate"
  conditions := [(.gt (.var "n") (.int 1)), (.or (.gt (.int (-1)) (.var "m")) (.eq (.var "m") (.int (-1)))), (.or (.gt (.int (-1)) (.var "m")) (.eq (.var "n") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "f") (.int 0)] }

def rule23_nondegenerate : CRule := { rule23 with
  id := rule23.id ++ "_nondegenerate"
  conditions := [(.gt (.var "n") (.int 1)), (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "f") (.int 0)] }

def rule24_nondegenerate : CRule := { rule24 with
  id := rule24.id ++ "_nondegenerate"
  conditions := [(.or (.gt (.int (-1)) (.var "m")) (.eq (.var "m") (.int (-1)))), (.or (.gt (.int (-1)) (.var "m")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

def rule25_nondegenerate : CRule := { rule25 with
  id := rule25.id ++ "_nondegenerate"
  conditions := [(.or (.gt (.var "m") (.int 1)) (.eq (.var "m") (.int 1))), (.or (.gt (.var "m") (.int 1)) (.eq (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))), (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule20_nondegenerate_real : rule20_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule20,rule20_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule20,rule20_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show rule20.conditions[0]! ∈ rule20_nondegenerate.conditions by simp [rule20,rule20_nondegenerate])
  norm_num [rule20,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show rule20.conditions[1]! ∈ rule20_nondegenerate.conditions by simp [rule20,rule20_nondegenerate])
  norm_num [rule20,Cond.Holds,Defined,eval,Interp.real] at bound1
  have bound2 := gs _ (show rule20.conditions[2]! ∈ rule20_nondegenerate.conditions by simp [rule20,rule20_nondegenerate])
  norm_num [rule20,Cond.Holds,Defined,eval,Interp.real] at bound2
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule20_nondegenerate.conditions by simp [rule20,rule20_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have bnd0 : n < -1 := by rw [en] at bound0; exact_mod_cast bound0
  have bnd1 : 1 < m := by
    rcases bound2 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n = -3 := by
        exact_mod_cast (show 2*(n:ℝ) = -3 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule20.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Fn.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule20,rule20_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul (pair.2.2 (by omega))
  have hn1 : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule20,rule20_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule20,rule20_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule20,rule20_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rule20.integrals[0]! ∈ rule20_nondegenerate.integrals by simp [rule20,rule20_nondegenerate])
    norm_num [rule20,rule20_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Lp45Elementary.secSlope phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Lp45Elementary.powerSlope u (m+(-2)) (fun h => pair.2.1 (by omega))
    have vp0 := OSR.Lp41ShiftedPower.next_deriv v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := (((up.const_mul ((env "a")^2)).mul vp).mul_const (((env "b")*(env "f")*((env "n")+1))⁻¹))
    have ans := explicit.add (slope.const_mul (-((env "a")^2*((env "m")+(-2))*((env "b")^2*((env "n")+1))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have stepm3 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show m+(-2)+1=m+(-1) by omega] at stepm3
      have stepm4 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show m+(-1)+1=m by omega] at stepm4
      have stepn5 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      have stepn6 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n+(1)) (fun h => pair.2.2 (by omega))
      rw [show n+(1)+1=n+(2) by omega] at stepn6
      simp only [stepn6,stepn5,stepm4,stepm3]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [Fn.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *

theorem rule22_nondegenerate_real : rule22_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule22,rule22_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule22,rule22_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show rule22.conditions[0]! ∈ rule22_nondegenerate.conditions by simp [rule22,rule22_nondegenerate])
  norm_num [rule22,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show rule22.conditions[1]! ∈ rule22_nondegenerate.conditions by simp [rule22,rule22_nondegenerate])
  norm_num [rule22,Cond.Holds,Defined,eval,Interp.real] at bound1
  have bound2 := gs _ (show rule22.conditions[2]! ∈ rule22_nondegenerate.conditions by simp [rule22,rule22_nondegenerate])
  norm_num [rule22,Cond.Holds,Defined,eval,Interp.real] at bound2
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule22_nondegenerate.conditions by simp [rule22,rule22_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have bnd0 : 1 < n := by rw [en] at bound0; exact_mod_cast bound0
  have bnd1 : m < -1 := by
    rcases bound2 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n=3 := by
        exact_mod_cast (show 2*(n:ℝ)=3 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule22.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Fn.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule22,rule22_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.2.1 (by omega))
  have hm0 : env "m" ≠ 0 := by rw [em]; exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule22,rule22_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule22,rule22_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule22,rule22_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rule22.integrals[0]! ∈ rule22_nondegenerate.integrals by simp [rule22,rule22_nondegenerate])
    norm_num [rule22,rule22_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Lp45Elementary.secSlope phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Lp45Elementary.powerSlope u m (fun h => pair.2.1 (by omega))
    have vp0 := OSR.Lp41ShiftedPower.next_deriv v (n+(-2)) (fun h => False.elim (by omega))
    rw [show n + (-2) + 1 = n + (-1) by omega] at vp0
    have vp := vp0
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "f")*(env "m"))⁻¹))
    have ans := explicit.add (slope.const_mul (-((env "b")^2*((env "n")+(-1))*((env "a")^2*(env "m"))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have stepm5 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m) (fun h => pair.2.1 (by omega))
      have stepm6 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m+(1)) (fun h => pair.2.1 (by omega))
      rw [show m+(1)+1=m+(2) by omega] at stepm6
      have stepn3 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show n+(-2)+1=n+(-1) by omega] at stepn3
      have stepn4 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show n+(-1)+1=n by omega] at stepn4
      simp only [stepn4,stepn3,stepm6,stepm5]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [Fn.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *

theorem rule23_nondegenerate_real : rule23_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule23,rule23_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule23,rule23_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show rule23.conditions[0]! ∈ rule23_nondegenerate.conditions by simp [rule23,rule23_nondegenerate])
  norm_num [rule23,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show rule23.conditions[1]! ∈ rule23_nondegenerate.conditions by simp [rule23,rule23_nondegenerate])
  norm_num [rule23,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule23_nondegenerate.conditions by simp [rule23,rule23_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have bnd0 : 1 < n := by rw [en] at bound0; exact_mod_cast bound0
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule23.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Fn.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule23,rule23_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule23,rule23_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule23,rule23_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule23,rule23_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rule23.integrals[0]! ∈ rule23_nondegenerate.integrals by simp [rule23,rule23_nondegenerate])
    norm_num [rule23,rule23_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Lp45Elementary.secSlope phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Lp45Elementary.powerSlope u m (fun h => pair.2.1 (by omega))
    have vp0 := OSR.Lp41ShiftedPower.next_deriv v (n+(-2)) (fun h => False.elim (by omega))
    rw [show n + (-2) + 1 = n + (-1) by omega] at vp0
    have vp := vp0
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "f")*((env "m")+(env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul (-((env "b")^2*((env "n")+(-1))*((env "m")+(env "n")+(-1))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have stepn3 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show n+(-2)+1=n+(-1) by omega] at stepn3
      have stepn4 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show n+(-1)+1=n by omega] at stepn4
      simp only [stepn4,stepn3]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [Fn.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

theorem rule24_nondegenerate_real : rule24_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule24,rule24_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule24,rule24_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show rule24.conditions[0]! ∈ rule24_nondegenerate.conditions by simp [rule24,rule24_nondegenerate])
  norm_num [rule24,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show rule24.conditions[1]! ∈ rule24_nondegenerate.conditions by simp [rule24,rule24_nondegenerate])
  norm_num [rule24,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hscale := gs _ (show (.ne (.var "b") (.int 0)) ∈ rule24_nondegenerate.conditions by simp [rule24,rule24_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule24_nondegenerate.conditions by simp [rule24,rule24_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have bnd0 : m < -1 := by
    rcases bound1 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n= -1 := by
        exact_mod_cast (show 2*(n:ℝ)= -1 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule24.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Fn.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule24,rule24_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.2.1 (by omega))
  have hm0 : env "m" ≠ 0 := by rw [em]; exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule24,rule24_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule24,rule24_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule24,rule24_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rule24.integrals[0]! ∈ rule24_nondegenerate.integrals by simp [rule24,rule24_nondegenerate])
    norm_num [rule24,rule24_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Lp45Elementary.secSlope phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Lp45Elementary.powerSlope u m (fun h => pair.2.1 (by omega))
    have vp0 := OSR.Lp41ShiftedPower.next_deriv v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := (((up.const_mul ((-1:ℝ))).mul vp).mul_const (((env "b")*(env "f")*(env "m"))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "m")+(env "n")+1)*((env "a")^2*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have stepm5 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m) (fun h => pair.2.1 (by omega))
      have stepm6 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m+(1)) (fun h => pair.2.1 (by omega))
      rw [show m+(1)+1=m+(2) by omega] at stepm6
      have stepn5 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      simp only [stepn5,stepm6,stepm5]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [Fn.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

theorem rule25_nondegenerate_real : rule25_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule25,rule25_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule25,rule25_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show rule25.conditions[0]! ∈ rule25_nondegenerate.conditions by simp [rule25,rule25_nondegenerate])
  norm_num [rule25,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show rule25.conditions[1]! ∈ rule25_nondegenerate.conditions by simp [rule25,rule25_nondegenerate])
  norm_num [rule25,Cond.Holds,Defined,eval,Interp.real] at bound1
  have bound2 := gs _ (show rule25.conditions[2]! ∈ rule25_nondegenerate.conditions by simp [rule25,rule25_nondegenerate])
  norm_num [rule25,Cond.Holds,Defined,eval,Interp.real] at bound2
  have hscale := gs _ (show (.ne (.var "b") (.int 0)) ∈ rule25_nondegenerate.conditions by simp [rule25,rule25_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule25_nondegenerate.conditions by simp [rule25,rule25_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have bnd0 : 1 < m := by
    rcases bound1 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n=1 := by
        exact_mod_cast (show 2*(n:ℝ)=1 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule25.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Fn.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule25,rule25_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule25,rule25_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule25,rule25_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule25,rule25_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rule25.integrals[0]! ∈ rule25_nondegenerate.integrals by simp [rule25,rule25_nondegenerate])
    norm_num [rule25,rule25_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Lp45Elementary.secSlope phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Lp45Elementary.powerSlope u (m+(-2)) (fun h => pair.2.1 (by omega))
    have vp0 := OSR.Lp41ShiftedPower.next_deriv v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := (((up.const_mul ((env "a")^2)).mul vp).mul_const (((env "b")*(env "f")*((env "m")+(env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "a")^2*((env "m")+(-2))*((env "m")+(env "n")+(-1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have stepm3 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show m+(-2)+1=m+(-1) by omega] at stepm3
      have stepm4 := OSR.Lp41ShiftedPower.next (env "a"*Fn.sec (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show m+(-1)+1=m by omega] at stepm4
      have stepn5 := OSR.Lp41ShiftedPower.next (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      simp only [stepn5,stepm4,stepm3]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [Fn.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem r4102c11_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule11.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule11.conditions[2]! ∈ rule11.conditions by simp [rule11])
  norm_num [rule11, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c11_n_binder (env : String → ℝ) (guards : ∀ g ∈ rule11.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rule11.conditions[3]! ∈ rule11.conditions by simp [rule11])
  norm_num [rule11, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c20_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule20.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule20.conditions[3]! ∈ rule20.conditions by simp [rule20])
  norm_num [rule20, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c20_n_binder (env : String → ℝ) (guards : ∀ g ∈ rule20.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rule20.conditions[4]! ∈ rule20.conditions by simp [rule20])
  norm_num [rule20, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c21_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule21.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule21.conditions[1]! ∈ rule21.conditions by simp [rule21])
  norm_num [rule21, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c21_n_binder (env : String → ℝ) (guards : ∀ g ∈ rule21.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rule21.conditions[2]! ∈ rule21.conditions by simp [rule21])
  norm_num [rule21, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c22_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule22.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule22.conditions[3]! ∈ rule22.conditions by simp [rule22])
  norm_num [rule22, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c22_n_binder (env : String → ℝ) (guards : ∀ g ∈ rule22.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rule22.conditions[4]! ∈ rule22.conditions by simp [rule22])
  norm_num [rule22, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c23_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule23.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule23.conditions[2]! ∈ rule23.conditions by simp [rule23])
  norm_num [rule23, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c23_n_binder (env : String → ℝ) (guards : ∀ g ∈ rule23.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rule23.conditions[3]! ∈ rule23.conditions by simp [rule23])
  norm_num [rule23, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c24_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule24.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule24.conditions[2]! ∈ rule24.conditions by simp [rule24])
  norm_num [rule24, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c24_n_binder (env : String → ℝ) (guards : ∀ g ∈ rule24.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rule24.conditions[3]! ∈ rule24.conditions by simp [rule24])
  norm_num [rule24, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c25_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule25.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule25.conditions[3]! ∈ rule25.conditions by simp [rule25])
  norm_num [rule25, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4102c25_n_binder (env : String → ℝ) (guards : ∀ g ∈ rule25.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rule25.conditions[4]! ∈ rule25.conditions by simp [rule25])
  norm_num [rule25, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4111c34_n_binder (env : String → ℝ) (guards : ∀ g ∈ S4_1_1_1.rule34.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show S4_1_1_1.rule34.conditions[2]! ∈ S4_1_1_1.rule34.conditions by simp [S4_1_1_1.rule34])
  norm_num [S4_1_1_1.rule34, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_0_2_r15 with non-degeneracy conditions (numerically checked) -/
def rule17_nondegenerate : CRule where
  id := "integration.rubi_4_1_0_2_r15_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int (-1))))
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int 0)]
  priority := 13741
  description := "RUBI 4.1.0.2 #15"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:15" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#15"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule17_nondegenerate_real : rule17_nondegenerate.Holds .real := by
  apply antideriv_open Calc.real rule17_nondegenerate.body rule17_nondegenerate.result
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule17_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule17_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx11 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  have guard0 := hcs (rule17_nondegenerate.conditions[0]!) (by simp [rule17_nondegenerate])
  norm_num [rule17_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard0
  have guard1 := hcs (rule17_nondegenerate.conditions[1]!) (by simp [rule17_nondegenerate])
  norm_num [rule17_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard1
  have intGuard0 : (m + n + 1 : ℤ) = 0 := by exact_mod_cast guard0
  have h0 := hF.self_of_nhds
  norm_num [rule17_nondegenerate, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rule17_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" * (Fn.sec (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "a" * (Fn.sec (env "e" + (env "f" * t))))^m = (env "a" * (Fn.sec (env "e" + (env "f" * t))))^(m + (-1)) * (env "a" * (Fn.sec (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" * (Fn.sec (env "e" + (env "f" * t))))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (env "a" * (Fn.sec (env "e" + (env "f" * t)))) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "a" * (Fn.sec (env "e" + (env "f" * t))))^(m + (-1)) = W0
  have dom1 : (env "b" * (Real.tan (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ n := by nextDom
  have power1_1 : (env "b" * (Real.tan (env "e" + (env "f" * t))))^(n + (1)) = (env "b" * (Real.tan (env "e" + (env "f" * t))))^n * (env "b" * (Real.tan (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Real.tan (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Real.tan (env "e" + (env "f" * t)))) n 1 dom1)
  try simp only [power1_1]
  generalize (env "b" * (Real.tan (env "e" + (env "f" * t))))^n = W1
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.0.2 #14: the prefactor `(a cot)ᵐ (b tan)ᵐ` is locally constant. -/
theorem rule16_fractional_real : rule16.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule16.conditions
    rule16.body rule16.result
      rule16.integrals
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨hm, hn⟩ := hcs
  have h5 : ∀ᶠ x in 𝓝 t, ∀ p, PowerExt.real.powDefined (b * Interp.real.tan (e + f * x)) p := by
    filter_upwards [h4] with x h p
    refine Or.inl (h.resolve_right ?_)
    rintro ⟨-, k, hk⟩
    exact hn k ((Interp.real.toInt?_eq _ _).2 hk)
  refine ⟨⟨h3, h5.mono fun x h => h _⟩, fun Φ h => ⟨⟨⟨h1, h2⟩, h3, h5.mono fun x h => h _⟩, ?_⟩⟩
  have e1 : ∀ v, Interp.real.fn .cot v = (Interp.real.tan v)⁻¹ := fun v => by
    rw [fc.tan_eq, fc.cot_eq, mul_inv, inv_inv, mul_comm]
  simp only [e1] at *
  have c0 := fc.tan_ne _ h3.self_of_nhds
  have ht : HasDerivAt (fun v => Interp.real.tan (e + f * v))
      ((Interp.real.cos (e + f * t) ^ 2)⁻¹ * f) t := by
    simp only [fc.tan_eq]
    refine ((chain (f := fun v => e + f * v) (fc.sin _)
      (((hasDerivAt_id' t).const_mul f).const_add e)).fun_mul
      ((chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add
      e)).fun_inv c0)).congr_deriv ?_
    have hs := fc.sq (e + f * t)
    field_simp
    linear_combination f * hs
  have hp := S4.real_pair (g := b) (h := a) ht (h5.self_of_nhds m) h2.self_of_nhds
  simp only [mul_comm (PowerExt.real.pow (b * _) m)] at hp
  refine S4.const_mul_d hp h ?_
  have hq := (A.add _ _ _ (h5.self_of_nhds m) (h5.self_of_nhds (n + -m))).2
  rw [show m + (n + -m) = n by ring] at hq
  rw [hq]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.1.0.2 #10: `(a sin)^m tan^n = (a sin)^(m+n) / (a^n cos^n)` for an integer `n`, where `m` is
not an integer. -/
theorem rule12_fractional_real : rule12.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule12.conditions
    rule12.body rule12.result
      rule12.integrals
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, S4_1.sin_r, S4_1.cos_r, S4_1.tan_r, S4_1.tanDef_r] at *
  obtain ⟨⟨j, hj⟩, hni⟩ := hcs
  rw [Interp.real.toInt?_eq] at hj
  subst hj
  obtain ⟨hS, hC, hT⟩ := hF
  have hS : ∀ᶠ x in 𝓝 t, 0 < a * Real.sin (e + f * x) :=
    hS.mono fun x h => h.resolve_right fun ⟨_, k, hk⟩ => hni k ((Interp.real.toInt?_eq _ _).2 hk)
  have ha : a ≠ 0 := fun h => by have := hS.self_of_nhds; rw [h, zero_mul] at this; exact this.false
  refine ⟨⟨hS.mono fun x h => Or.inl h, hC.mono fun x h => Or.inr ⟨h, j, rfl⟩,
    hC.mono fun x h => Or.inl (by rw [Real.rpow_intCast]; exact zpow_ne_zero _ h)⟩,
    fun Φ i1 => ⟨⟨Or.inr ⟨ha, j, rfl⟩, Or.inl (by rw [Real.rpow_intCast]; exact zpow_ne_zero _ ha)⟩,
      (i1.const_mul _).congr_deriv ?_⟩⟩
  have hs := hS.self_of_nhds
  have hc := hC.self_of_nhds
  have hsn : Real.sin (e + f * t) ≠ 0 := right_ne_zero_of_mul hs.ne'
  rw [Real.rpow_add hs, Real.tan_eq_sin_div_cos]
  simp only [Real.rpow_intCast]
  rw [mul_zpow, div_zpow]
  generalize (a * Real.sin (e + f * t)) ^ m = U
  have := zpow_ne_zero j ha
  have := zpow_ne_zero j hc
  have := zpow_ne_zero j hsn
  field_simp

end

section
open OSR OSR.Calculus

/-- `rubi4102r7` with the condition `f ≠ 0`. -/
def rule9_nondegenerate : CRule :=
  { rule9 with
    id := rule9.id ++ "_nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .or (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (.ne (.var "m") (.int 1))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #7: raising `n` by 2. -/
theorem rubi4102r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body
        rule9_nondegenerate.result
      rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, rule9, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hi2, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hba.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hd2.self_of_nhds ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_tan fc hbb0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (n + 1) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.tan (e + f * t)) (n + 2) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 2 :=
    K.pow_shift hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 2) = W2 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  rubi4102r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF
  .complex :=
  rubi4102r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4102r3` with the condition `f ≠ 0`. -/
def rule5_nondegenerate : CRule :=
  { rule5 with
    id := rule5.id ++ "_nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .or (.gt (.int (-1)) (.var "m")) (.eq (.var "m") (.int (-1))),
    .or (.gt (.int (-1)) (.var "m")) (.eq (.var "n") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #3: raising `m` by 2 and lowering `n` by 2. -/
theorem rubi4102r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body
        rule5_nondegenerate.result
      rule5_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule5_nondegenerate, rule5, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, -, -, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hd1.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * I.tan (e + f * v)) hd3.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_tan fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (n + (-1)) = P.pow (b * I.tan (e + f * t)) n /
    (b * I.tan (e + f * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (b * I.tan (e + f * t)) (n + (-2)) = P.pow (b * I.tan (e + f * t)) n /
    (b * I.tan (e + f * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 2) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + (-2)) = W2 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 2) = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi4102r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF
  .complex :=
  rubi4102r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4102r8` with the conditions `f ≠ 0` and `m ≠ 0`. -/
def rule10_nondegenerate : CRule :=
  { rule10 with
    id := rule10.id ++ "_nondegenerate"
    conditions := [.or (.gt (.var "m") (.int 1)) (.eq (.var "m") (.int 1)),
    .or (.gt (.var "m") (.int 1)) (.eq (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0), .ne (.var
      "m") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #8: lowering `m` by 2. -/
theorem rubi4102r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions
      rule10_nondegenerate.body
        rule10_nondegenerate.result
      rule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_nondegenerate, rule10, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨-, -, hi1, hi2, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hba.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * I.tan (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_tan fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (n + (-1)) = P.pow (b * I.tan (e + f * t)) n /
    (b * I.tan (e + f * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a * I.sin (e + f * t)) (m + (-2)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-2)) = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  field_simp
  grind

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  rubi4102r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF
  .complex :=
  rubi4102r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi4102r4` with the condition `f ≠ 0`. -/
def rule6_nondegenerate : CRule :=
  { rule6 with
    id := rule6.id ++ "_nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .or (.ge (.int 1) (.var "m")) (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #4: lowering `n` by 2. -/
theorem rubi4102r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body
        rule6_nondegenerate.result
      rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, rule6, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hi1, hi2, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hba.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * I.tan (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_tan fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (n + (-1)) = P.pow (b * I.tan (e + f * t)) n /
    (b * I.tan (e + f * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (b * I.tan (e + f * t)) (n + (-2)) = P.pow (b * I.tan (e + f * t)) n /
    (b * I.tan (e + f * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + (-2)) = W2 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi4102r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF
  .complex :=
  rubi4102r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4102r6` with the condition `f ≠ 0`. -/
def rule8_nondegenerate : CRule :=
  { rule8 with
    id := rule8.id ++ "_nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #6: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi4102r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body
        rule8_nondegenerate.result
      rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, rule8, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬m = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hba.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hd3.self_of_nhds ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_tan fc hbb0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a * I.sin (e + f * t)) (m + (-2)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (b * I.tan (e + f * t)) (n + 1) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (b * I.tan (e + f * t)) (n + 2) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 2 :=
    K.pow_shift hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 2) = W2 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-2)) = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  field_simp
  grind

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  rubi4102r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF
  .complex :=
  rubi4102r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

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

/-- 4.1.0.2 #11: raising `m` by 2. -/
theorem r4102c11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions
      rule11_nondegenerate.body
      rule11_nondegenerate.result rule11_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule11_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb3m := hb3.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hb1c := left_ne_zero_of_mul hb10
  have hb3c := left_ne_zero_of_mul hb30
  have ht := Toolkit.hasDerivAt_interp_tan_linear trig tri.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hb1q.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb3m.self_of_nhds (ht.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_two _ hb10, K.pow_add_neg_one _ hb30]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.tan (e + f * t)) n = W
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n + 1 = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hn3 hg1 hg2 hb10 hb30 hb1c hb3c hl1 tri hc0 hs0
  grind

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real :=
  r4102c11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule11_nondegenerate_fractional_complex : rule11_nondegenerate.HoldsF .complex :=
  r4102c11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.0.2 #15: closed form. -/
theorem rubi4102r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivHoldsUnderF I P "x" rule17_nondegenerate.conditions
      rule17_nondegenerate.body
      rule17_nondegenerate.result := by
  intro env hcs t hF
  simp [rule17_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have ht := Toolkit.hasDerivAt_interp_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).neg).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  field_simp
  clear hn1 hn2 hn3 hb20 hb40 hb2c hb4c tri hc0 hs0
  grind

theorem rule17_nondegenerate_fractional_real : rule17_nondegenerate.HoldsF .real :=
  rubi4102r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rule17_nondegenerate_fractional_complex : rule17_nondegenerate.HoldsF .complex :=
  rubi4102r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients

/-- 4.1.0.2 #20: lowering `m` by 2 and raising `n` by 2. -/
theorem r4102c20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule20_nondegenerate.conditions
      rule20_nondegenerate.body
      rule20_nondegenerate.result rule20_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule20_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hl2, -, -, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 : ¬m = 0 := by
    rcases hl2 with h | h
    · exact (ord.1 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_interp_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2n.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hg1 hg2 hg3 hb20 hb40 hl1 hl2 tri hc0 hs0
  grind

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF .real :=
  r4102c20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF .complex :=
  r4102c20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.0.2 #21: raising `n` by 2. -/
theorem r4102c21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule21_nondegenerate.conditions
      rule21_nondegenerate.body
      rule21_nondegenerate.result rule21_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule21_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_interp_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hg1 hg2 hg3 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem rule21_nondegenerate_fractional_real : rule21_nondegenerate.HoldsF .real :=
  r4102c21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule21_nondegenerate_fractional_complex : rule21_nondegenerate.HoldsF .complex :=
  r4102c21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.0.2 #22: raising `m` by 2 and lowering `n` by 2. -/
theorem r4102c22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule22_nondegenerate.conditions
      rule22_nondegenerate.body
      rule22_nondegenerate.result rule22_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule22_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hl2, -, -, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 : ¬m = 0 := by
    rcases hl2 with h | h
    · exact (ord.2 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_interp_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4m.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb40, K.pow_add_two _ hb20, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  field_simp
  subst hz2 hz4
  clear hn1 hg1 hg2 hg3 hb20 hb40 hl1 hl2 tri hc0 hs0
  grind

theorem rule22_nondegenerate_fractional_real : rule22_nondegenerate.HoldsF .real :=
  r4102c22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule22_nondegenerate_fractional_complex : rule22_nondegenerate.HoldsF .complex :=
  r4102c22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.0.2 #23: lowering `n` by 2. -/
theorem r4102c23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions
      rule23_nondegenerate.body
      rule23_nondegenerate.result rule23_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule23_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_interp_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4m.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb40, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : m + n + -1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
  r4102c23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex :=
  r4102c23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.0.2 #24: raising `m` by 2. -/
theorem r4102c24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions
      rule24_nondegenerate.body
      rule24_nondegenerate.result rule24_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule24_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, -, -, hn1, hn2⟩ := hcs
  have hl1 : ¬m = 0 := by
    rcases hl1 with h | h
    · exact (ord.2 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬m = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_interp_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40, K.pow_add_two _ hb20]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  field_simp
  subst hz2 hz4
  clear hn1 hn2 hg1 hg2 hg3 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem rule24_nondegenerate_fractional_real : rule24_nondegenerate.HoldsF .real :=
  r4102c24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule24_nondegenerate_fractional_complex : rule24_nondegenerate.HoldsF .complex :=
  r4102c24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.0.2 #25: lowering `m` by 2. -/
theorem r4102c25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule25_nondegenerate.conditions
      rule25_nondegenerate.body
      rule25_nondegenerate.result rule25_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule25_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 : ¬m = 0 := by
    rcases hl1 with h | h
    · exact (ord.1 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_interp_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.sec (e + f * v)) hb2n.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a * I.fn Op1.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : m + n + -1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hn3 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem rule25_nondegenerate_fractional_real : rule25_nondegenerate.HoldsF .real :=
  r4102c25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule25_nondegenerate_fractional_complex : rule25_nondegenerate.HoldsF .complex :=
  r4102c25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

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

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule19_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule19.x rule19.conditions rule19.body rule19.result
      rule19.integrals rule19.substs :=
  antiderivSubstHoldsF_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.line_self _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_sec A (by decide) hF
    refine ⟨hcos, hcos, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.spot_of v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have hT : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.mon 0 0 (-2) 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalF I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [Bases.mon, hc', mul_comm])
    exact Mono.congr (.right (.absorb (m := "m") K vsec hm (.of_agree (.pow (.app2 _ (S.var (by
      decide)) (.to_var (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.pow K
      (.add_square_var K hy ⟨trivial, Int.cast_one⟩ q1) (.add (.half K (S.int_var (m := "m") hm (by
      decide)) (jm) (by ring)) (.mul (.lit (-1)) (.lit 1))))) (by ring) (by ring) (by ring) (by ring)

theorem rule19_fractional_real : CRule.HoldsF rule19 .real :=
  rule19_substF PowerCalc.real FunCalc.real

theorem rule19_fractional_complex : CRule.HoldsF rule19 .complex :=
  rule19_substF PowerCalc.complex FunCalc.complex

end

/-! Substitutions whose integrand is a monomial in two functions -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule18_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule18.x rule18.conditions rule18.body rule18.result
      rule18.integrals rule18.substs :=
  antiderivSubstHoldsF_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0A : env "a" ≠ 0 := h0a
    obtain ⟨jn, hn⟩ := odd_param K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.var (m := "a") (by decide) (by decide)) (.inv K (.var (m
      := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.line_self _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_sec A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq u ▸ fun h => right_ne_zero_of_mul
      (K.base_ne (m := "n") (e := (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))))) (by decide) hF) ((congrArg I.tan ((fr.arg _ (.update
      v)).2.trans (congrArg (fun w => env "e" + env "f" * w) (Function.update_self ..)))).trans h))
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hq0 := (TrigPair.sec (P := P) A).square u hcos
    have hr0 : env "a" ≠ 0 := h0A
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), (env "a"), (1), (I.fn .sec)
      u, hr0, one_ne_zero, (A.sec_eq u ▸ inv_ne_zero hcos), rfl, fun N ha hb hc' ht hφ => ⟨1, 0, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.spot_of v (1 * (I.fn .sec) u) ((I.fn .sec) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .sec) u) "x" = (I.fn .sec) u :=
      (Function.update_self ..).trans (one_mul _)
    have hT : evalF I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = (I.fn .sec) u := congrArg ((I.fn .sec)) hφ
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          simp only [zpow_ofNat]
          ring)
      hq
    have g1 : (env "a" * (I.fn .sec) u) = N.mon 1 0 0 1 := by simp [Bases.mon, ha, ht]
    have vg1 : evalF I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sec (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = _ := (congrArg (fun w => (env "a" * (I.fn
      .sec) w)) hφ).trans g1
    have vtan : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 0 := (congrArg I.tan hφ).trans (by simp [Bases.mon,
      hc', mul_comm])
    exact Mono.congr (.right (.absorb_right (m := "n") K (value_one_mul (hc _ (List.mem_of_getElem?
      (i := 7) rfl)) (by decide) vtan) hn (.shift (m := "m") (z := -1) K (.app2 _ (S.var (by decide))
      (.to_var (hT.trans hy.symm))) vg1 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env "m" + (((-1 : ℤ) :
      𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring))))
      (.pow K (.add_square_var K hy ⟨trivial, by simp only [evalF, Int.cast_neg, Int.cast_one]⟩ q1)
      (.half K (.add (S.int_var (m := "n") hn (by decide)) (.mul (.lit (-1)) (.lit 1))) (jn) (by
      ring)))) (by ring) (by ring) (by ring) (by ring)

theorem rule18_fractional_real : CRule.HoldsF rule18 .real :=
  rule18_substF PowerCalc.real FunCalc.real

theorem rule18_fractional_complex : CRule.HoldsF rule18 .complex :=
  rule18_substF PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction (derivative% rule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  replace H6 := H6.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp1 := L.half_pow (v := b * I.tan (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (b * I.tan
      (e + f * x)) 2 * (b * I.tan (e + f * x))) 1 H6
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination b * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan hn1
  have hn3 : a * I.sin (e + f * x) ≠ 0 := by
    rw [show a * I.sin (e + f * x) = a * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H1) (hn2)
  have hp2 := L.half_pow (v := a * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a * I.sin
      (e + f * x)) 2 * (a * I.sin (e + f * x))) 1 (L.root_pow _ _ H4 hn3)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true] at H7 ⊢
  have hn4 : I.root (a * I.sin (e + f * x)) 2 * (a * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a * I.sin (e + f * x)) 2 * (a * I.sin (e + f * x)) = a * I.sin
        (e + f * x) * I.root (a * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (hn2)) ((L.root_ne H4 hn3))
  have hn5 : b * f * I.root (b * I.tan (e + f * x)) 2 ≠ 0 := by
    rw [show b * f * I.root (b * I.tan (e + f * x)) 2 = b * f * I.root (b * I.tan
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨H5, hr1⟩, Or.inr hp2.1, hn4⟩, ⟨⟨⟨H4, ⟨H5, hr1⟩, hn5⟩, pow_ne_zero _ (H3)⟩,
      fun _ => hn3, fun _ => FnDeriv.tan L.fn H5 rfl, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  refine eq_of_relation ((a * I.cos (e + f * x) * I.root (b * I.tan (e + f * x)) 2 ^ 2 + b * I.cos
      (e + f * x) ^ 2 * I.root (a * I.sin (e + f * x)) 2 ^ 2 - b * I.cos (e + f * x) * I.sin
      (e + f * x) * I.tan (e + f * x) * I.root (a * I.sin (e + f * x)) 2 ^ 2 - b * I.sin
      (e + f * x) ^ 2 * I.root (a * I.sin (e + f * x)) 2 ^ 2) / (I.cos (e + f * x) * I.sin
      (e + f * x) * I.tan (e + f * x) * I.root (a * I.sin (e + f * x)) 2 * I.root (b * I.tan
      (e + f * x)) 2 * b ^ 2)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_relation ((-I.root (a * I.sin (e + f * x)) 2) / (b * I.tan (e + f * x) * I.root
      (b * I.tan (e + f * x)) 2 * I.cos (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_relation ((a) / (I.cos (e + f * x) * I.tan (e + f * x) * I.root (a * I.sin
      (e + f * x)) 2 * I.root (b * I.tan (e + f * x)) 2 * b ^ 2)) hs1 ?_
  have hs2 := L.root_sq _ H4
  refine eq_of_relation ((-1) / (b * I.tan (e + f * x) * I.root (a * I.sin (e + f * x)) 2 * I.root
      (b * I.tan (e + f * x)) 2 * I.cos (e + f * x) ^ 2)) hs2 ?_
  refine eq_of_relation ((a) / (b * I.cos (e + f * x) * I.tan (e + f * x) * I.root (a * I.sin
      (e + f * x)) 2 * I.root (b * I.tan (e + f * x)) 2)) (L.fn.tan_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H5)
  have hx2 : I.root (a * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H4 hn3)
  have hx3 : I.root (b * I.tan (e + f * x)) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H6))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize I.root (b * X2) 2 = X3 at *
  generalize I.root (a * X1) 2 = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  field_simp
  ring

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_reduction Laws.real

theorem rule7_fractional_complex : rule7.HoldsF .complex := rule7_reduction Laws.complex

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨hq1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = 1 - n := by linear_combination hq1
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := b * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a * I.sin (e + f * x)) (e := (1 - n) + -1) (r := P.pow (a * I.sin
      (e + f * x)) (1 - n) * (a * I.sin (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow (b * I.tan
      (e + f * x)) n * ((b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨⟨H6, H7, hp1.1⟩, mul_ne_zero (H2) (H3)⟩, fun _ => FnDeriv.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a * I.sin (e + f * x)) (1 - n) * P.pow (b * I.tan
      (e + f * x)) n * I.cos (e + f * x))) / (I.sin (e + f * x) * I.tan (e + f * x) ^ 2))
      (L.fn.tan_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H7)
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination a * h)
  have hn2 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination b * h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (b * X2) n = X3 at *
  generalize P.pow (a * X1) (1 - n) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize eD1 : 1 - n = D1 at *
  field_simp
  subst eD1
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := (rule1_reduction Laws.real).noIntegrals

theorem rule1_fractional_complex : rule1.HoldsF .complex := (rule1_reduction
    Laws.complex).noIntegrals

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule13_nondegenerate : CRule := { rule13 with
  id := rule13.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "a") (.var "b")) (.int 0)), .or (.int
      (.var "n")) (.nint (.var "m"))] }

theorem rule13_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions rule13_nondegenerate.body
        rule13_nondegenerate.result rule13_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule13_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule13_nondegenerate, rule13, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hl1 : P.powDefined (a * I.sin (e + f * x)) n := Mo.lift L.pow H1 Ho2
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.sin (e + f * x) * h)
  have hn2 : 1 / a ≠ 0 := by
    rw [show 1 / a = (1) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hn3 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.tan (e + f * x) * h)
  have hn4 : a * b ≠ 0 := by
    rw [show a * b = a * b by ring]
    exact mul_ne_zero (hn1) (hn3)
  have hc1 : PowerIs P (b / a) n _ := Mo.const Ho1 (1 / a) hn2 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hn7 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination a * h)
  have hm1 : PowerIs P (I.cos (e + f * x)) n ((P.pow (b * I.tan (e + f * x)) n)⁻¹ * (P.pow
      (a * I.sin (e + f * x)) n * P.pow (b / a) n)) := (Mo.mul (Mo.inv (PowerIs.of H3)) (Mo.mul
      (PowerIs.of hl1) hc1)).congr (by
      have hz0 : a ≠ 0 := hn1; have hz1 : b ≠ 0 := hn3; have hz2 : I.sin (e + f * x) ≠ 0 :=
        hn7; simp only [L.fn.tan_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := I.cos (e + f * x)) (e := n) (r := (P.pow (b * I.tan (e + f * x)) n)⁻¹ *
      (P.pow (a * I.sin (e + f * x)) n * P.pow (b / a) n)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := I.cos (e + f * x)) (e := n + -1) (r := (P.pow (b * I.tan
      (e + f * x)) n)⁻¹ * (P.pow (a * I.sin (e + f * x)) n * P.pow (b / a) n) * (I.cos
      (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := b * I.tan (e + f * x)) (e := n + -1) (r := P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x))⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a * I.sin (e + f * x)) (e := n + -1) (r := P.pow (a * I.sin
      (e + f * x)) n * (a * I.sin (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift₂ (v := a * I.sin (e + f * x)) (e := m + n) (r := P.pow (a * I.sin
      (e + f * x)) m * P.pow (a * I.sin (e + f * x)) n) 1 1 0 H1 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H3))) (mul_ne_zero ((L.pow_ne hl1))
      ((L.pow_ne hc1.1)))⟩, ⟨⟨⟨hp1.1, H2, H3⟩, hl1, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.tan L.fn H2 rfl⟩, fun ψ => ?_⟩
  refine eq_of_relation ((-(P.pow (b / a) n * f * n * ψ * (I.cos (e + f * x) - I.sin
      (e + f * x) * I.tan (e + f * x)))) / (I.sin (e + f * x) * I.tan (e + f * x))) (L.fn.tan_eq
      (e + f * x)) ?_
  have hc2 : PowerIs P (b / a) n _ := Mo.const Ho1 (1 / a) hn2 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hm2 : PowerIs P (b / a) n (P.pow (b / a) n) := hc2.congr (by
      have hz0 : b ≠ 0 := hn3; have hz1 : a ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := b / a) (e := n) (r := P.pow (b / a) n) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (a * I.sin (e + f * x)) n ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (b * I.tan (e + f * x)) n ≠ 0 := (L.pow_ne H3)
  have hx3 : P.pow (b / a) n ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H2)
  have hn11 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination b * h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a * X1) m = X3 at *
  generalize P.pow (b * X2) n = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize P.pow (a * X1) n = X6 at *
  generalize P.pow (b / a) n = X7 at *
  field_simp
  ring

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real :=
    rule13_nondegenerate_reduction Laws.real .real

def rule14_nondegenerate : CRule := { rule14 with
  id := rule14.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "a") (.var "b")) (.int 0)), .or (.int
      (.var "n")) (.nint (.var "m"))] }

theorem rule14_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions rule14_nondegenerate.body
        rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule14_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule14_nondegenerate, rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := b * I.tan (e + f * x)) (e := n + 1) (r := P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x))) 1 1 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hl1 : P.powDefined (a * I.sin (e + f * x)) (n + 1) := Mo.lift L.pow H1 (int_or Ho2 Ho2 1 0 1
      (by push_cast; ring))
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.sin (e + f * x) * h)
  have hn2 : 1 / a ≠ 0 := by
    rw [show 1 / a = (1) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hn3 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.tan (e + f * x) * h)
  have hn4 : a * b ≠ 0 := by
    rw [show a * b = a * b by ring]
    exact mul_ne_zero (hn1) (hn3)
  have hc1 : PowerIs P (b / a) (n + 1) _ := Mo.const (int_or Ho1 Ho1 1 0 1 (by push_cast; ring))
      (1 / a) hn2 (by first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hn7 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination a * h)
  have hm1 : PowerIs P (I.cos (e + f * x)) (n + 1) ((P.pow (b * I.tan (e + f * x)) n * (b * I.tan
      (e + f * x)))⁻¹ * (P.pow (a * I.sin (e + f * x)) (n + 1) * P.pow (b / a) (n + 1))) := (Mo.mul
      (Mo.inv hp1) (Mo.mul (PowerIs.of hl1) hc1)).congr (by
      have hz0 : a ≠ 0 := hn1; have hz1 : b ≠ 0 := hn3; have hz2 : I.sin (e + f * x) ≠ 0 :=
        hn7; simp only [L.fn.tan_eq]; first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := I.cos (e + f * x)) (e := n + 1) (r := (P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x)))⁻¹ * (P.pow (a * I.sin (e + f * x)) (n + 1) * P.pow
      (b / a) (n + 1))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := I.cos (e + f * x)) (e := n + 1 + -1) (r := (P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x)))⁻¹ * (P.pow (a * I.sin (e + f * x)) (n + 1) * P.pow
      (b / a) (n + 1)) * (I.cos (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := b * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (b * I.tan
      (e + f * x)) n) 1 0 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (a * I.sin
      (e + f * x)) (n + 1) * (a * I.sin (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := a * I.sin (e + f * x)) (e := m + n) (r := P.pow (a * I.sin
      (e + f * x)) m * P.pow (a * I.sin (e + f * x)) (n + 1) * (a * I.sin (e + f * x))⁻¹) 1 1
      (-1) H1 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp7 := L.shift (v := I.cos (e + f * x)) (e := n) (r := (P.pow (b * I.tan (e + f * x)) n *
      (b * I.tan (e + f * x)))⁻¹ * (P.pow (a * I.sin (e + f * x)) (n + 1) * P.pow (b / a)
      (n + 1)) * (I.cos (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  have hn9 : b * P.pow (a * I.sin (e + f * x)) (n + 1) ≠ 0 := by
    rw [show b * P.pow (a * I.sin (e + f * x)) (n + 1) = P.pow (a * I.sin (e + f * x))
        (n + 1) * b by ring]
    exact mul_ne_zero ((L.pow_ne hl1)) (hn3)
  refine ⟨⟨hp6.1, hp7.1, mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero ((L.pow_ne H3))
      ((L.pow.ne_zero _ _ H3)))) (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))) (inv_ne_zero
      ((L.fn.tan_ne _ H2)))⟩, ⟨⟨⟨hp2.1, H2, hp1.1⟩, hl1, hn9⟩, fun _ => FnDeriv.tan L.fn H2 rfl⟩,
      fun ψ => ?_⟩
  refine eq_of_relation ((P.pow (a * I.sin (e + f * x)) m * P.pow (b * I.tan
      (e + f * x)) n * b * I.cos (e + f * x) * I.tan (e + f * x) - P.pow (b / a)
      (n + 1) * a * I.cos (e + f * x) * f * n * ψ - P.pow (b / a) (n + 1) * a * I.cos
      (e + f * x) * f * ψ + P.pow (b / a) (n + 1) * a * f * n * I.sin (e + f * x) * I.tan
      (e + f * x) * ψ + P.pow (b / a) (n + 1) * a * f * I.sin (e + f * x) * I.tan
      (e + f * x) * ψ) / (b * I.sin (e + f * x) * I.tan (e + f * x))) (L.fn.tan_eq (e + f * x)) ?_
  have hc2 : PowerIs P (b / a) (n + 1) _ := Mo.const (int_or Ho1 Ho1 1 0 1 (by push_cast; ring))
      (1 / a) hn2 (by first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hm2 : PowerIs P (b / a) (n + 1) (P.pow (b / a) (n + 1)) := hc2.congr (by
      have hz0 : b ≠ 0 := hn3; have hz1 : a ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp8 := L.shift (v := b / a) (e := n + 1) (r := P.pow (b / a) (n + 1)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (a * I.sin (e + f * x)) (n + 1) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (b * I.tan (e + f * x)) n ≠ 0 := (L.pow_ne H3)
  have hx3 : P.pow (b / a) (n + 1) ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H2)
  have hn12 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination b * h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a * X1) m = X3 at *
  generalize P.pow (b * X2) n = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize P.pow (a * X1) (n + 1) = X6 at *
  generalize P.pow (b / a) (n + 1) = X7 at *
  field_simp
  ring

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real :=
    rule14_nondegenerate_reduction Laws.real .real

end

end OSR.Rubi.S4_1_0_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_0_2.rule11_fractional_complex : OSR.Rubi.S4_1_0_2.rule11.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule11_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_0_2.rule11, OSR.Rubi.S4_1_0_2.rule11_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule11])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S4_1_0_2.rule11])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule11])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule11])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_0_2.rule11_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule11_fractional_real : OSR.Rubi.S4_1_0_2.rule11.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule11_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_0_2.rule11, OSR.Rubi.S4_1_0_2.rule11_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule11])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S4_1_0_2.rule11])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule11])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule11])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_0_2.rule11_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_2.rule11_real : OSR.Rubi.S4_1_0_2.rule11.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_2.rule11_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_0_2.rule11, OSR.Rubi.S4_1_0_2.rule11_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule11])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S4_1_0_2.rule11])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule11])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule11])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_0_2.rule11_nondegenerate_real

theorem OSR.Rubi.S4_1_0_2.rule20_fractional_complex : OSR.Rubi.S4_1_0_2.rule20.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule20_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule20, OSR.Rubi.S4_1_0_2.rule20_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule20_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule20_fractional_real : OSR.Rubi.S4_1_0_2.rule20.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule20_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule20, OSR.Rubi.S4_1_0_2.rule20_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule20_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_2.rule20_real : OSR.Rubi.S4_1_0_2.rule20.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_2.rule20_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule20, OSR.Rubi.S4_1_0_2.rule20_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule20_nondegenerate_real

theorem OSR.Rubi.S4_1_0_2.rule21_fractional_complex : OSR.Rubi.S4_1_0_2.rule21.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule21, OSR.Rubi.S4_1_0_2.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule21_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule21_fractional_real : OSR.Rubi.S4_1_0_2.rule21.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule21, OSR.Rubi.S4_1_0_2.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule21_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_2.rule21_real : OSR.Rubi.S4_1_0_2.rule21.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_2.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule21, OSR.Rubi.S4_1_0_2.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule21_nondegenerate_real

theorem OSR.Rubi.S4_1_0_2.rule22_fractional_complex : OSR.Rubi.S4_1_0_2.rule22.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule22_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule22, OSR.Rubi.S4_1_0_2.rule22_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule22_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule22_fractional_real : OSR.Rubi.S4_1_0_2.rule22.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule22_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule22, OSR.Rubi.S4_1_0_2.rule22_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule22_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_2.rule22_real : OSR.Rubi.S4_1_0_2.rule22.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_2.rule22_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule22, OSR.Rubi.S4_1_0_2.rule22_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule22_nondegenerate_real

theorem OSR.Rubi.S4_1_0_2.rule23_fractional_complex : OSR.Rubi.S4_1_0_2.rule23.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule23, OSR.Rubi.S4_1_0_2.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule23_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule23_fractional_real : OSR.Rubi.S4_1_0_2.rule23.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule23, OSR.Rubi.S4_1_0_2.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule23_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_2.rule23_real : OSR.Rubi.S4_1_0_2.rule23.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_2.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule23, OSR.Rubi.S4_1_0_2.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule23_nondegenerate_real

theorem OSR.Rubi.S4_1_0_2.rule24_fractional_complex : OSR.Rubi.S4_1_0_2.rule24.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule24, OSR.Rubi.S4_1_0_2.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule24_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule24_fractional_real : OSR.Rubi.S4_1_0_2.rule24.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule24, OSR.Rubi.S4_1_0_2.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule24_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_2.rule24_real : OSR.Rubi.S4_1_0_2.rule24.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_2.rule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule24, OSR.Rubi.S4_1_0_2.rule24_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule24_nondegenerate_real

theorem OSR.Rubi.S4_1_0_2.rule25_fractional_complex : OSR.Rubi.S4_1_0_2.rule25.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule25_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule25, OSR.Rubi.S4_1_0_2.rule25_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule25_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule25_fractional_real : OSR.Rubi.S4_1_0_2.rule25.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule25_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule25, OSR.Rubi.S4_1_0_2.rule25_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule25_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_2.rule25_real : OSR.Rubi.S4_1_0_2.rule25.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_2.rule25_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule25, OSR.Rubi.S4_1_0_2.rule25_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule25_nondegenerate_real

theorem OSR.Rubi.S4_1_0_2.rule17_fractional_complex : OSR.Rubi.S4_1_0_2.rule17.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_0_2.rule17, OSR.Rubi.S4_1_0_2.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule17])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule17])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule17])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule17])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_0_2.rule17_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule17_fractional_real : OSR.Rubi.S4_1_0_2.rule17.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_0_2.rule17, OSR.Rubi.S4_1_0_2.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule17])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule17])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule17])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule17])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_0_2.rule17_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_2.rule17_real : OSR.Rubi.S4_1_0_2.rule17.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_2.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_0_2.rule17, OSR.Rubi.S4_1_0_2.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule17])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule17])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule17])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_0_2.rule17])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_0_2.rule17_nondegenerate_real

theorem OSR.Rubi.S4_1_0_2.rule2_complex : OSR.Rubi.S4_1_0_2.rule2.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_0_2.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule2, OSR.Rubi.S4_1_0_2.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule2_nondegenerate_complex

theorem OSR.Rubi.S4_1_0_2.rule2_real : OSR.Rubi.S4_1_0_2.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_2.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule2, OSR.Rubi.S4_1_0_2.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule2_nondegenerate_real

theorem OSR.Rubi.S4_1_0_2.rule5_fractional_complex : OSR.Rubi.S4_1_0_2.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule5, OSR.Rubi.S4_1_0_2.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule5_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule5_fractional_real : OSR.Rubi.S4_1_0_2.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule5, OSR.Rubi.S4_1_0_2.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_2.rule6_fractional_complex : OSR.Rubi.S4_1_0_2.rule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule6_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule6, OSR.Rubi.S4_1_0_2.rule6_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule6_fractional_real : OSR.Rubi.S4_1_0_2.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule6_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule6, OSR.Rubi.S4_1_0_2.rule6_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_2.rule8_fractional_complex : OSR.Rubi.S4_1_0_2.rule8.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule8_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule8, OSR.Rubi.S4_1_0_2.rule8_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule8_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule8_fractional_real : OSR.Rubi.S4_1_0_2.rule8.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule8_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule8, OSR.Rubi.S4_1_0_2.rule8_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule8_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_2.rule9_fractional_complex : OSR.Rubi.S4_1_0_2.rule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule9, OSR.Rubi.S4_1_0_2.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule9_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule9_fractional_real : OSR.Rubi.S4_1_0_2.rule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule9, OSR.Rubi.S4_1_0_2.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule9_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_2.rule10_fractional_complex : OSR.Rubi.S4_1_0_2.rule10.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_2.rule10_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule10, OSR.Rubi.S4_1_0_2.rule10_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule10_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_2.rule10_fractional_real : OSR.Rubi.S4_1_0_2.rule10.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_2.rule10_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_2.rule10, OSR.Rubi.S4_1_0_2.rule10_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_2.rule10_nondegenerate_fractional_real
