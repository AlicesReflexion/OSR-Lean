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
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_0_1.Stated
public import OSR.Rubi.C4.S4_1_0_2.Stated
public import OSR.Rubi.C4.S4_1_0_3.Stated
public import OSR.Rubi.C4.S4_1_1_1.Stated
public import OSR.Rubi.C4.S4_1_1_2.Stated
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Rubi.C4.S4_5_1_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialCarry
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_0_3

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 OSR.NextInv Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

lemma reciprocalSquarePower (c:ℝ) (k:ℤ) (hc:c≠0) :
    (c⁻¹^2)^(k-1)*(c⁻¹^2)=(c^(2*k))⁻¹ := by
  rw [← zpow_add_one₀ (pow_ne_zero 2 (inv_ne_zero hc)), show k-1+1=k by omega, zpow_mul]
  simp

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_0_3_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_4_1_0_3_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .int (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)]
  priority := 19674
  description := "RUBI 4.1.0.3 #2"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n:2" "4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m#2"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 OSR.NextInv Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  apply chain rule2_nondegenerate.body (rule2_nondegenerate.integrals[0]!).2 (rule2_nondegenerate.substs[0]!).2 (coefficient rule2_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rn [rule2_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rule2_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have g2 := hc _ (show rule2_nondegenerate.conditions[2]! ∈ rule2_nondegenerate.conditions by simp [rule2_nondegenerate])
  rn [rule2_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,Cond.Holds,em,en] at g2
  have g3 := hc _ (show rule2_nondegenerate.conditions[3]! ∈ rule2_nondegenerate.conditions by simp [rule2_nondegenerate])
  rn [rule2_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,Cond.Holds,em,en] at g3
  obtain ⟨k,hk⟩ := g2
  have ek := (intValue?_eq _ _).1 hk
  have hmrel : km+kn=2*k := by
    have eq : (km:ℝ)+kn = 2*(k:ℝ) := by linarith only [ek]
    exact_mod_cast eq
  have hkpred : intValue? ((((km:ℝ)+kn)*(1/2:ℝ)) + -1) = some (k-1) := (intValue?_eq _ _).2 (by rw [ek]; push_cast; ring)
  let z := env "e"+env "f"*t
  have ht := hF.self_of_nhds
  rn [rule2_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,em,en] at ht
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have co : Real.cos z≠0 := by tauto
  have Q : 1+Real.tan z^2=(Real.cos z)⁻¹^2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [co]; linear_combination Real.sin_sq_add_cos_sq z
  have dzT := (Real.hasDerivAt_tan co).comp t dz
  have si : Real.sin z≠0 := by tauto
  have tn : Real.tan z≠0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero si co
  have nearT := eventually_ne_nhds tn
  have nearZ : ∀ᶠ w in 𝓝 t, Real.cos (env "e"+env "f"*w)≠0 := by
    filter_upwards [hF] with w hw
    rn [rule2_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,em,en] at hw
    tauto
  rn [rule2_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,coefficient,em,en,hk,hkpred]
  refine ⟨g3,nearZ,⟨fun _ => Eventually.of_forall fun x => by positivity,fun _ => nearT, nearT.mono fun _ h => zpow_ne_zero _ h⟩,_,dzT,?_⟩
  change (Real.sin z^km)⁻¹*(Real.cos z^kn)⁻¹ =
    (env "f")⁻¹*((1+Real.tan z^2)^(k-1)*(Real.tan z^km)⁻¹)*(1/Real.cos z^2*(env "f"*1))
  have eq := reciprocalSquarePower (Real.cos z) k co
  rw [← hmrel, zpow_add₀ co] at eq
  have pa := zpow_ne_zero km co
  have pb := zpow_ne_zero kn co
  have ps := zpow_ne_zero km si
  rw [Q,Real.tan_eq_sin_div_cos,div_zpow]
  field_simp [g3,co,pa,pb,ps] at eq ⊢
  linear_combination -eq

end

section
open OSR OSR.Calculus

def rule8_nondegenerate : CRule := { rule8 with
  id := rule8.id ++ "_nondegenerate"
  conditions := [(.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule8_nondegenerate_real : rule8_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule8_nondegenerate,rule8,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule8_nondegenerate,rule8,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show rule8.conditions[0]! ∈ rule8_nondegenerate.conditions by simp [rule8,rule8_nondegenerate])
  norm_num [rule8,Cond.Holds,Defined,eval,Interp.real] at bound0
  have hscale := gs _ (show (.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0))) ∈ rule8_nondegenerate.conditions by simp [rule8,rule8_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule8_nondegenerate.conditions by simp [rule8,rule8_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hmM3 : intValue? (env "m"+(-3:ℝ)) = some (m+(-3)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have bnd : 1<n := by rw [en] at bound0; exact_mod_cast bound0
  have point (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) rule8.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m<0 → (env "a"*Fn.csc (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Fn.sec (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule8_nondegenerate,rule8,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have beforeShift (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) rule8.body)
      (neg : m-1 < 0) : (env "a"*Fn.csc (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    by_cases h : m=0
    · have hscale' := hscale.resolve_right (by rw [em,h]; simp)
      exact mul_ne_zero hscale' (by simp [Fn.csc,H.1])
    · exact H.2.2.1 (by omega)
  have pair := point t source.self_of_nhds
  have nzExp : env "n"+(-1) ≠ 0 := by rw [en]; exact_mod_cast (show n+(-1)≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule8,rule8_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule8_nondegenerate,rule8,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have prev := beforeShift v hv
    norm_num [rule8_nondegenerate,rule8,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rule8.integrals[0]! ∈ rule8_nondegenerate.integrals by simp [rule8,rule8_nondegenerate])
    norm_num [rule8_nondegenerate,rule8,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Lp46Elementary.cscSlope phase (env "a") pair.1
    have v := OSR.Lp45Elementary.secSlope phase (env "b") pair.2.1
    have up := OSR.Lp45Elementary.powerSlope u (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
    have vp := OSR.Lp45Elementary.powerSlope v (n+(-1)) (fun h => False.elim (by omega))
    have explicit := (((up.const_mul ((env "a")*(env "b"))).mul vp).mul_const (((env "f")*((env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "b")^2*((env "m")+(env "n")+(-2))*((env "n")+(-1))⁻¹))
    convert ans using 1
    · push_cast
      have stepm4 := OSR.Lp41ShiftedPower.next (env "a"*Fn.csc (env "e"+env "f"*t)) (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
      rw [show (m+(-1))+1=m by omega] at stepm4
      have stepn3 := OSR.Lp41ShiftedPower.next (env "b"*Fn.sec (env "e"+env "f"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show (n+(-2))+1=(n+(-1)) by omega] at stepn3
      have stepn4 := OSR.Lp41ShiftedPower.next (env "b"*Fn.sec (env "e"+env "f"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show (n+(-1))+1=n by omega] at stepn4
      simp only [stepn4,stepn3,stepm4]
      rw [←em,←en,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,Fn.sec,one_div]
      have sn := pair.1
      have co := pair.2.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rule9_nondegenerate : CRule := { rule9 with
  id := rule9.id ++ "_nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "m")), (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule9_nondegenerate,rule9,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule9_nondegenerate,rule9,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show rule9.conditions[0]! ∈ rule9_nondegenerate.conditions by simp [rule9,rule9_nondegenerate])
  norm_num [rule9,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show rule9.conditions[1]! ∈ rule9_nondegenerate.conditions by simp [rule9,rule9_nondegenerate])
  norm_num [rule9,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hscale := gs _ (show (.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0))) ∈ rule9_nondegenerate.conditions by simp [rule9,rule9_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule9_nondegenerate.conditions by simp [rule9,rule9_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hmM3 : intValue? (env "m"+(-3:ℝ)) = some (m+(-3)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have bnd : m < -1 := by rw [em] at bound0; exact_mod_cast bound0
  have point (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) rule9.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m<0 → (env "a"*Fn.csc (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Fn.sec (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule9_nondegenerate,rule9,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have beforeShift (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) rule9.body)
      (neg : n-1 < 0) : (env "b"*Fn.sec (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    by_cases h : n=0
    · have hscale' := hscale.resolve_right (by rw [en,h]; simp)
      exact mul_ne_zero hscale' (by simp [Fn.sec,H.2.1])
    · exact H.2.2.2 (by omega)
  have pair := point t source.self_of_nhds
  have scaleNZ := left_ne_zero_of_mul (pair.2.2.1 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule9,rule9_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule9_nondegenerate,rule9,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have prev := beforeShift v hv
    norm_num [rule9_nondegenerate,rule9,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rule9.integrals[0]! ∈ rule9_nondegenerate.integrals by simp [rule9,rule9_nondegenerate])
    norm_num [rule9_nondegenerate,rule9,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Lp46Elementary.cscSlope phase (env "a") pair.1
    have v := OSR.Lp45Elementary.secSlope phase (env "b") pair.2.1
    have up := OSR.Lp45Elementary.powerSlope u (m+(1)) (fun h => pair.2.2.1 (by omega))
    have vp := OSR.Lp45Elementary.powerSlope v (n+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "a")*(env "f")*((env "m")+(env "n")))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "m")+1)*((env "a")^2*((env "m")+(env "n")))⁻¹))
    convert ans using 1
    · push_cast
      have stepm5 := OSR.Lp41ShiftedPower.next (env "a"*Fn.csc (env "e"+env "f"*t)) m (fun h => pair.2.2.1 (by omega))
      have stepm6 := OSR.Lp41ShiftedPower.next (env "a"*Fn.csc (env "e"+env "f"*t)) (m+(1)) (fun h => pair.2.2.1 (by omega))
      rw [show (m+(1))+1=(m+(2)) by omega] at stepm6
      have stepn4 := OSR.Lp41ShiftedPower.next (env "b"*Fn.sec (env "e"+env "f"*t)) (n+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
      rw [show (n+(-1))+1=n by omega] at stepn4
      simp only [stepn4,stepm6,stepm5]
      rw [←em,←en,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,Fn.sec,one_div]
      have sn := pair.1
      have co := pair.2.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rule10_nondegenerate : CRule := { rule10 with
  id := rule10.id ++ "_nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "n")), (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule10_nondegenerate_real : rule10_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule10_nondegenerate,rule10,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule10_nondegenerate,rule10,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show rule10.conditions[0]! ∈ rule10_nondegenerate.conditions by simp [rule10,rule10_nondegenerate])
  norm_num [rule10,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound1 := gs _ (show rule10.conditions[1]! ∈ rule10_nondegenerate.conditions by simp [rule10,rule10_nondegenerate])
  norm_num [rule10,Cond.Holds,Defined,eval,Interp.real] at bound1
  have hscale := gs _ (show (.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0))) ∈ rule10_nondegenerate.conditions by simp [rule10,rule10_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule10_nondegenerate.conditions by simp [rule10,rule10_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hmM3 : intValue? (env "m"+(-3:ℝ)) = some (m+(-3)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have bnd : n < -1 := by rw [en] at bound0; exact_mod_cast bound0
  have point (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) rule10.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m<0 → (env "a"*Fn.csc (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Fn.sec (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule10_nondegenerate,rule10,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have beforeShift (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) rule10.body)
      (neg : m-1 < 0) : (env "a"*Fn.csc (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    by_cases h : m=0
    · have hscale' := hscale.resolve_right (by rw [em,h]; simp)
      exact mul_ne_zero hscale' (by simp [Fn.csc,H.1])
    · exact H.2.2.1 (by omega)
  have pair := point t source.self_of_nhds
  have scaleNZ := left_ne_zero_of_mul (pair.2.2.2 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule10,rule10_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule10_nondegenerate,rule10,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have prev := beforeShift v hv
    norm_num [rule10_nondegenerate,rule10,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rule10.integrals[0]! ∈ rule10_nondegenerate.integrals by simp [rule10,rule10_nondegenerate])
    norm_num [rule10_nondegenerate,rule10,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Lp46Elementary.cscSlope phase (env "a") pair.1
    have v := OSR.Lp45Elementary.secSlope phase (env "b") pair.2.1
    have up := OSR.Lp45Elementary.powerSlope u (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
    have vp := OSR.Lp45Elementary.powerSlope v (n+(1)) (fun h => pair.2.2.2 (by omega))
    have explicit := (((up.const_mul (-(env "a"))).mul vp).mul_const (((env "b")*(env "f")*((env "m")+(env "n")))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n")+1)*((env "b")^2*((env "m")+(env "n")))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · push_cast
      have stepm4 := OSR.Lp41ShiftedPower.next (env "a"*Fn.csc (env "e"+env "f"*t)) (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
      rw [show (m+(-1))+1=m by omega] at stepm4
      have stepn5 := OSR.Lp41ShiftedPower.next (env "b"*Fn.sec (env "e"+env "f"*t)) n (fun h => pair.2.2.2 (by omega))
      have stepn6 := OSR.Lp41ShiftedPower.next (env "b"*Fn.sec (env "e"+env "f"*t)) (n+(1)) (fun h => pair.2.2.2 (by omega))
      rw [show (n+(1))+1=(n+(2)) by omega] at stepn6
      simp only [stepn6,stepn5,stepm4]
      rw [←em,←en,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,Fn.sec,one_div]
      have sn := pair.1
      have co := pair.2.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem r4103c8_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule8.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule8.conditions[1]! ∈ rule8.conditions by simp [rule8])
  norm_num [rule8, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4103c8_n_binder (env : String → ℝ) (guards : ∀ g ∈ rule8.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rule8.conditions[2]! ∈ rule8.conditions by simp [rule8])
  norm_num [rule8, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4103c9_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule9.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule9.conditions[2]! ∈ rule9.conditions by simp [rule9])
  norm_num [rule9, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4103c9_n_binder (env : String → ℝ) (guards : ∀ g ∈ rule9.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rule9.conditions[3]! ∈ rule9.conditions by simp [rule9])
  norm_num [rule9, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4103c10_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule10.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule10.conditions[2]! ∈ rule10.conditions by simp [rule10])
  norm_num [rule10, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4103c10_n_binder (env : String → ℝ) (guards : ∀ g ∈ rule10.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rule10.conditions[3]! ∈ rule10.conditions by simp [rule10])
  norm_num [rule10, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4511c10_n_binder (env : String → ℝ) (guards : ∀ g ∈ S4_5_1_1.rule10.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show S4_5_1_1.rule10.conditions[2]! ∈ S4_5_1_1.rule10.conditions by simp [S4_5_1_1.rule10])
  norm_num [S4_5_1_1.rule10, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4511c12_n_binder (env : String → ℝ) (guards : ∀ g ∈ S4_5_1_1.rule12.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show S4_5_1_1.rule12.conditions[2]! ∈ S4_5_1_1.rule12.conditions by simp [S4_5_1_1.rule12])
  norm_num [S4_5_1_1.rule12, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4511c17_n_binder (env : String → ℝ) (guards : ∀ g ∈ S4_5_1_1.rule17.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show S4_5_1_1.rule17.conditions[2]! ∈ S4_5_1_1.rule17.conditions by simp [S4_5_1_1.rule17])
  norm_num [S4_5_1_1.rule17, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4511c20_n_binder (env : String → ℝ) (guards : ∀ g ∈ S4_5_1_1.rule20.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show S4_5_1_1.rule20.conditions[2]! ∈ S4_5_1_1.rule20.conditions by simp [S4_5_1_1.rule20])
  norm_num [S4_5_1_1.rule20, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rule14_nondegenerate : CRule := { rule14 with
  id := rule14.id ++ "_nondegenerate"
  conditions := [] ++ [(.ne (.var "a") (.int 0)), (.ne (.var "b") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rule14_nondegenerate_real : rule14_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule14,rule14_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule14,rule14_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have guard0 := gs _ (show ((.ne (.var "a") (.int 0))) ∈ rule14_nondegenerate.conditions by simp [rule14,rule14_nondegenerate])
  have guard1 := gs _ (show ((.ne (.var "b") (.int 0))) ∈ rule14_nondegenerate.conditions by simp [rule14,rule14_nondegenerate])
  have q0 : intValue? (env "m"+(-1)) = some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "n"+1) = some (n+1) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have q2 : intValue? (-env "m") = some (-m) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q3 : intValue? (-env "n") = some (-n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  norm_num [Cond.Holds,Defined,eval,Interp.real,hm,hn,q0,q1,q2,q3] at guard0
  norm_num [Cond.Holds,Defined,eval,Interp.real,hm,hn,q0,q1,q2,q3] at guard1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule14,rule14_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [rule14,rule14_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3,Fn.sec,Fn.csc] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [rule14,rule14_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3,Fn.sec,Fn.csc] at hv ⊢
    grind
  · have slope := slopes _ (show rule14.integrals[0]! ∈ rule14_nondegenerate.integrals by simp [rule14,rule14_nondegenerate])
    norm_num [rule14,rule14_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3,Fn.sec,Fn.csc] at slope ⊢
    let K := (env "a")^m*(env "a")^m*((env "b")^n*(env "b")^n)
    have localK (v:ℝ) (hv : Defined .real (Function.update env "x" v) rule14.body) :
        env "a"^2*(env "b"^2)⁻¹*(env "a"*(Real.cos (env "e"+env "f"*v))⁻¹)^(m+ -1)*
          (env "b"*(Real.sin (env "e"+env "f"*v))⁻¹)^(n+1)*(env "a"*Real.cos (env "e"+env "f"*v))^(m+ -1)*
          (env "b"*Real.sin (env "e"+env "f"*v))^(n+1)=K := by
      norm_num [rule14,Defined,eval,Interp.real,hm,hn] at hv
      have hc : Real.cos (env "e"+env "f"*v) ≠ 0 := by tauto
      have hs : Real.sin (env "e"+env "f"*v) ≠ 0 := by tauto
      dsimp [K]
      simp only [mul_zpow,inv_zpow,zpow_add₀ guard0,zpow_add₀ guard1,zpow_one,zpow_neg_one]
      field_simp [zpow_ne_zero _ hc,zpow_ne_zero _ hs,guard0,guard1]
    apply ((slope.const_mul K).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [source] with v hv
      rw [localK v hv]
    · dsimp [K]
      simp only [mul_zpow,inv_zpow,mul_inv_rev,inv_inv]
      field_simp [zpow_ne_zero _ guard0,zpow_ne_zero _ guard1]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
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

/-- 4.1.0.3 #12: the prefactor is locally constant. -/
theorem rule12_fractional_real : rule12.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule12.conditions
    rule12.body rule12.result
      rule12.integrals
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  simp only [fc.sec_eq, fc.csc_eq] at *
  have h5 : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (a * Interp.real.sin (e + f * x)) m :=
    h2.mono fun x h => by simpa using S4.real_def_inv h
  have h6 : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (b * Interp.real.cos (e + f * x)) n :=
    h4.mono fun x h => by simpa using S4.real_def_inv h
  have ng : ∀ u p : ℝ, PowerExt.real.powDefined u p →
      PowerExt.real.powDefined u (-p) ∧ PowerExt.real.pow u (-p) = (PowerExt.real.pow u p)⁻¹ := by
    intro u p h
    have := A.mul_int u p (-1) h
    simpa using this
  refine ⟨⟨h5.mono fun x h => (ng _ _ h).1, h6.mono fun x h => (ng _ _ h).1⟩,
    fun Φ h => ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, ?_⟩⟩
  have p1 := S4.real_pair (u := fun v => Interp.real.sin (e + f * v))
    (chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h5.self_of_nhds h2.self_of_nhds
  have p2 := S4.real_pair (u := fun v => Interp.real.cos (e + f * v))
    (chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h6.self_of_nhds h4.self_of_nhds
  have p3 := (p1.fun_mul p2).congr_deriv (show _ = (0 : ℝ) by ring)
  have ef : (fun v => PowerExt.real.pow (a * (Interp.real.sin (e + f * v))⁻¹) m *
      PowerExt.real.pow (b * (Interp.real.cos (e + f * v))⁻¹) n * PowerExt.real.pow
        (a * Interp.real.sin (e + f * v)) m *
      PowerExt.real.pow (b * Interp.real.cos (e + f * v)) n) = fun v =>
      PowerExt.real.pow (a * Interp.real.sin (e + f * v)) m * PowerExt.real.pow
        (a * (Interp.real.sin (e + f * v))⁻¹) m *
      (PowerExt.real.pow (b * Interp.real.cos (e + f * v)) n *
        PowerExt.real.pow (b * (Interp.real.cos (e + f * v))⁻¹) n) := by
    funext v
    ring
  rw [← ef] at p3
  refine S4.const_mul_d p3 h ?_
  have n1 := A.ne_zero _ _ h5.self_of_nhds
  have n2 := A.ne_zero _ _ h6.self_of_nhds
  rw [(ng _ _ h5.self_of_nhds).2, (ng _ _ h6.self_of_nhds).2]
  field_simp

end

section
open OSR OSR.Calculus

/-- `rubi4103r5` with the condition `f ≠ 0`. -/
def rule5_nondegenerate : CRule :=
  { rule5 with
    id := rule5.id ++ "_nondegenerate"
    conditions := [.gt (.var "m") (.int 1),
    .gt (.int (-1)) (.var "n"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.3 #5: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi4103r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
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
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.sec_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn Op1.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + 2) :=
    hbd.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn Op1.csc (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬m + -1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.csc (e + f * v)) hd3.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hd4.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_sec fc hbc0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.fn Op1.csc (e + f * t)) (m + (-1)) = P.pow (a * I.fn Op1.csc (e + f * t))
    m / (a * I.fn Op1.csc (e + f * t)) ^ 1 := by
    rw [K.pow_shift hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a * I.fn Op1.csc (e + f * t)) (m + (-2)) = P.pow (a * I.fn Op1.csc (e + f * t))
    m / (a * I.fn Op1.csc (e + f * t)) ^ 2 := by
    rw [K.pow_shift hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + 1) = P.pow (b * I.fn Op1.sec (e + f * t)) n
    * (b * I.fn Op1.sec (e + f * t)) ^ 1 :=
    K.pow_shift hbd0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + 2) = P.pow (b * I.fn Op1.sec (e + f * t)) n
    * (b * I.fn Op1.sec (e + f * t)) ^ 2 :=
    K.pow_shift hbd0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq, fc.csc_eq] at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) (m + (-1)) = W1 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) (m + (-2)) = W2 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 1) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 2) = W4 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) m = W5 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_a : a ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbd_b : b ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : m + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi4103r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF
  .complex :=
  rubi4103r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4103r6` with the condition `f ≠ 0`. -/
def rule6_nondegenerate : CRule :=
  { rule6 with
    id := rule6.id ++ "_nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.3 #6: raising `m` by 2 and lowering `n` by 2. -/
theorem rubi4103r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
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
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.sec_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn Op1.csc (e + f * x)) (m + 2) :=
    hbb.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn Op1.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.csc (e + f * v)) hd3.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hd4.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_sec fc hbc0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn Op1.sec (e + f * t))
    n / (b * I.fn Op1.sec (e + f * t)) ^ 1 := by
    rw [K.pow_shift hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + (-2)) = P.pow (b * I.fn Op1.sec (e + f * t))
    n / (b * I.fn Op1.sec (e + f * t)) ^ 2 := by
    rw [K.pow_shift hbd0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (a * I.fn Op1.csc (e + f * t)) (m + 1) = P.pow (a * I.fn Op1.csc (e + f * t)) m
    * (a * I.fn Op1.csc (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (a * I.fn Op1.csc (e + f * t)) (m + 2) = P.pow (a * I.fn Op1.csc (e + f * t)) m
    * (a * I.fn Op1.csc (e + f * t)) ^ 2 :=
    K.pow_shift hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq, fc.csc_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-2)) = W2 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) (m + 1) = W3 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) (m + 2) = W4 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W5 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_a : a ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbd_b : b ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi4103r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF
  .complex :=
  rubi4103r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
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

theorem real_neg (u p : ℝ) (h : PowerExt.real.powDefined u p) :
    PowerExt.real.pow u p ≠ 0 ∧ PowerExt.real.pow u (-p) = (PowerExt.real.pow u p)⁻¹ ∧
      PowerExt.real.powDefined u (-p) := by
  change u ^ p ≠ 0 ∧ u ^ (-p) = (u ^ p)⁻¹ ∧ _
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨(Real.rpow_pos_of_pos h p).ne', Real.rpow_neg h.le p, Or.inl h⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨zpow_ne_zero k h, rfl, Or.inr ⟨h, -k, rfl⟩⟩

theorem real_flip (a c p : ℝ) (h : PowerExt.real.powDefined (a * c⁻¹) p) :
    PowerExt.real.powDefined (a * c) p := by
  rcases h with h | ⟨h, k, rfl⟩
  · left
    have hc : c ≠ 0 := by rintro rfl; simp at h
    have : a * c = a * c⁻¹ * c ^ 2 := by field_simp
    rw [this]; positivity
  · exact Or.inr ⟨mul_ne_zero (left_ne_zero_of_mul h) (inv_eq_zero.not.1
      (right_ne_zero_of_mul h)), k, rfl⟩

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

/-- 4.1.0.3 #8: lowering `n` by 2. -/
theorem r4103c8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body
      rule8_nondegenerate.result rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_interp_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.csc (e + f * v)) hb2m.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hb4m.self_of_nhds (hse.const_mul _))).mul_const
    _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_one _ hb40, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn Op1.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hg1 hb20 hb40 hb2c hb4c hl1 tri hc0 hs0
  grind

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  r4103c8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
  r4103c8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.0.3 #9: raising `m` by 2. -/
theorem r4103c9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body
      rule9_nondegenerate.result rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_interp_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.csc (e + f * v)) hb2p.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hb4m.self_of_nhds (hse.const_mul _))).mul_const
    _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40, K.pow_add_two _ hb20]
  generalize P.pow (a * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn Op1.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hn3 hg1 hg2 hb20 hb40 hb2c hb4c hl1 tri hc0 hs0
  grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  r4103c9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  r4103c9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.0.3 #10: raising `n` by 2. -/
theorem r4103c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions
      rule10_nondegenerate.body
      rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_interp_csc_linear trig tri.2.2.1 e f t hs0
  refine ((((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.csc (e + f * v)) hb2m.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hb4p.self_of_nhds (hse.const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn Op1.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hn3 hg1 hg2 hb20 hb40 hb2c hb4c hl1 tri hc0 hs0
  grind

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  r4103c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
  r4103c10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 4.1.0.3 #14: rewriting as another integral. -/
theorem r4103c14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (flip : ∀ a c p, P.powDefined (a * c⁻¹) p → P.powDefined (a * c) p) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions
      rule14_nondegenerate.body
      rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule14_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨ha, hb⟩ := hcs
  obtain ⟨⟨hd1, hb1⟩, hd2, hb2⟩ := hF
  have hb3 := hb1.mono fun x h => flip _ _ _ (tri.2.1 _ ▸ h)
  have hb4 := hb2.mono fun x h => flip _ _ _ (tri.2.2.1 _ ▸ h)
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb3m := hb3.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨⟨hb3.mono fun x h => ?_, hb4.mono fun x h => ?_⟩, fun Φ h1 =>
    ⟨⟨⟨⟨⟨Or.inl (pow_ne_zero 2 hb), hd1, hb1m⟩, hd2, hb2p⟩, hb3m⟩, hb4p⟩, ?_⟩⟩
  · exact (neg _ _ h).2.2
  · exact (neg _ _ h).2.2
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 := right_ne_zero_of_mul hb30
  have hs0 := right_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_interp_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.fn .sec (e + f * v))
      hb1m.self_of_nhds (hse.const_mul _)).const_mul _).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn .csc (e + f * v))
      hb2p.self_of_nhds (hcs'.const_mul _))).mul
    (K.hasDerivAt_comp' (f := fun v => a * I.cos (e + f * v))
      hb3m.self_of_nhds (hc.const_mul _))).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v))
      hb4p.self_of_nhds (hs.const_mul _))).mul h1 |>.congr_deriv ?_
  simp only [Pi.mul_apply]
  obtain ⟨hV, hV', -⟩ := neg _ _ hb3.self_of_nhds
  obtain ⟨hW, hW', -⟩ := neg _ _ hb4.self_of_nhds
  rw [hV', hW', K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_one _ hb30,
    K.pow_add_one _ hb40]
  generalize P.pow (a * I.cos (e + f * t)) m = V at *
  generalize P.pow (b * I.sin (e + f * t)) n = W at *
  generalize P.pow (a * I.fn .sec (e + f * t)) m = U
  generalize P.pow (b * I.fn .csc (e + f * t)) n = T
  simp only [tri.2.1, tri.2.2.1]
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  field_simp
  ring

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real :=
  r4103c14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients real_neg
    real_flip

/-- #14 fails over `ℂ`: at `a = i`, `b = 1`, `m = 1/2`, `n = 0` and `cos (e + f x) = i`, the base
`a sec` is `1`, but `a cos` is `-1`, on the branch cut. -/
theorem rule14_nondegenerate_fractional_counterexample_complex :
    ¬rule14_nondegenerate.HoldsF .complex := by
  intro h
  obtain ⟨z, hz⟩ := Complex.cos_surjective Complex.I
  have hsin : Complex.sin z ≠ 0 := by
    intro h0
    have := Complex.sin_sq_add_cos_sq z
    rw [h0, hz, Complex.I_sq] at this
    norm_num at this
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "e" then z else
    if s = "m" then 2⁻¹ else if s = "n" then 0 else 1
  have hcs : ∀ c ∈ rule14_nondegenerate.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [rule14_nondegenerate, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex,
      env]
  have hc : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.cos (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp [hz])
  have hs : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.sin (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simpa using hsin)
  have hb : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.I * FnC.sec (z + v) ∈ Complex.slitPlane := by
    have hcont : ContinuousAt (fun v => Complex.I * (1 / Complex.cos (z + v))) 0 :=
      continuousAt_const.mul (continuousAt_const.div (by fun_prop) (by simp [hz]))
    exact hcont.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [hz]))
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule14_nondegenerate.body := by
    simp [rule14_nondegenerate, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
    exact ⟨⟨hc, hb.mono fun _ h => Or.inl h⟩, hs, hs.mono fun _ h => Or.inr
      ⟨by simpa [FnC.csc] using h,
      0, by simp⟩⟩
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule14_nondegenerate, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
    Function.update, hz] at hI
  obtain ⟨k, hk⟩ := hI.1.resolve_left (by simp [Complex.mem_slitPlane_iff])
  exact Toolkit.complex_half_ne_intCast (-k) (by push_cast; rw [← hk]; ring)

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule3_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule3.x rule3.conditions rule3.body rule3.result
      rule3.integrals rule3.substs :=
  antiderivSubstHoldsF_pair (by decide) (.csc A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := odd_param_succ K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0n : env "n" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int (-1)) (.inv K (.mul (.var (m := "f") (by decide) (by
      decide)) (.pow_int (z := 2 * jn - 1) K (.var (m := "a") (by decide) (by decide)) h0a (.var (m
      := "n") (by decide) (by decide)) hn)) (mul_ne_zero h0f (zpow_ne_zero _ h0a))))
    refine ⟨_, _, _, _, fr.line_scaled (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_sec A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_of_csc A (by decide) hF
    refine ⟨hsin, (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), 1, env "a", (I.fn .csc) u,
      one_ne_zero, h0a, (A.csc_eq u ▸ inv_ne_zero hsin), rfl, fun N ha hb hc' ht hφ => ⟨0, -2 * jn +
      2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jn + 2 : ℤ) = (env "a" ^ (2 * jn - 1 : ℤ))⁻¹ * env "a" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0a]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.spot_of v (env "a" * (I.fn .csc) u) (env "a" * (I.fn .csc) u) (one_mul _)
    have hy : Function.update env "x" (env "a" * (I.fn .csc) u) "x" = env "a" * (I.fn .csc) u :=
      Function.update_self ..
    have hT : evalF I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .csc (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * (I.fn .csc) u := congrArg (fun w
      => env "a" * (I.fn .csc) w) hφ
    have hs : evalF I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .csc (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = N.mon 0 1 0 1 := hT.trans (by simp
      [Bases.mon, hb, ht])
    have hq := (TrigPair.csc (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : (-1) + (env "a" * (I.fn .csc) u / env "a") ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalF I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 (-1) 1 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq, A.cos_cot _ hsin]
          simp [Bases.mon, hc', ht, A.csc_eq, mul_comm])
    exact Mono.congr (.right (.absorb_right (m := "n") K vsec hn (.shift (m := "m") (z := 2 * jn -
      2) K (.to_var (hT.trans hy.symm)) hs ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ (show ((env "m" +
      env "n") + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((2 * jn - 2 : ℤ) : 𝕜) from (by
          rw [hn]
          push_cast
          ring))))
      (.pow K (.pow K (.add_square_div K hy h0a ⟨trivial, by simp only [evalF, Int.cast_neg,
      Int.cast_one]⟩ q1) (.half K (.add (S.int_var (m := "n") hn (by decide)) (.lit 1)) (jn) (by
      ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule3_fractional_real : CRule.HoldsF rule3 .real :=
  rule3_substF PowerCalc.real FunCalc.real

theorem rule3_fractional_complex : CRule.HoldsF rule3 .complex :=
  rule3_substF PowerCalc.complex FunCalc.complex

theorem rule4_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule4.x rule4.conditions rule4.body rule4.result
      rule4.integrals rule4.substs :=
  antiderivSubstHoldsF_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := odd_param_succ K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0n : env "n" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.var (m := "f") (by decide) (by
      decide)) (.pow_int (z := 2 * jn - 1) K (.var (m := "a") (by decide) (by decide)) h0a (.var (m
      := "n") (by decide) (by decide)) hn)) (mul_ne_zero h0f (zpow_ne_zero _ h0a))))
    refine ⟨_, _, _, _, fr.line_scaled (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_sec A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_of_csc A (by decide) hF
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), 1, env "a", (I.fn .sec) u,
      one_ne_zero, h0a, (A.sec_eq u ▸ inv_ne_zero hcos), rfl, fun N ha hb hc' ht hφ => ⟨0, -2 * jn +
      2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jn + 2 : ℤ) = (env "a" ^ (2 * jn - 1 : ℤ))⁻¹ * env "a" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0a]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.spot_of v (env "a" * (I.fn .sec) u) (env "a" * (I.fn .sec) u) (one_mul _)
    have hy : Function.update env "x" (env "a" * (I.fn .sec) u) "x" = env "a" * (I.fn .sec) u :=
      Function.update_self ..
    have hT : evalF I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sec (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * (I.fn .sec) u := congrArg (fun w
      => env "a" * (I.fn .sec) w) hφ
    have hs : evalF I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sec (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = N.mon 0 1 0 1 := hT.trans (by simp
      [Bases.mon, hb, ht])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (env "a" * (I.fn .sec) u / env "a") ^ 2 = N.mon 0 0 2 0 := N.mon_of (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcsc : evalF I P (Function.update env "x" v) (.app1 .csc (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 (-1) 1 := (congrArg (I.fn .csc) hφ).trans (by
          rw [A.csc_eq, A.sin_tan _ hcos]
          simp [Bases.mon, hc', ht, A.sec_eq, mul_comm])
    exact Mono.congr (.right (.absorb_right (m := "n") K vcsc hn (.shift (m := "m") (z := 2 * jn -
      2) K (.to_var (hT.trans hy.symm)) hs ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ (show ((env "m" +
      env "n") + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((2 * jn - 2 : ℤ) : 𝕜) from (by
          rw [hn]
          push_cast
          ring))))
      (.pow K (.pow K (.add_square_div K hy h0a ⟨trivial, by simp only [evalF, Int.cast_neg,
      Int.cast_one]⟩ q1) (.half K (.add (S.int_var (m := "n") hn (by decide)) (.lit 1)) (jn) (by
      ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule4_fractional_real : CRule.HoldsF rule4 .real :=
  rule4_substF PowerCalc.real FunCalc.real

theorem rule4_fractional_complex : CRule.HoldsF rule4 .complex :=
  rule4_substF PowerCalc.complex FunCalc.complex

end

end OSR.Rubi.S4_1_0_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_0_3.rule10_fractional_complex : OSR.Rubi.S4_1_0_3.rule10.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_3.rule10_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_0_3.rule10, OSR.Rubi.S4_1_0_3.rule10_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule10])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_1_0_3.rule10])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule10])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule10])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_0_3.rule10_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_3.rule10_fractional_real : OSR.Rubi.S4_1_0_3.rule10.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_3.rule10_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_0_3.rule10, OSR.Rubi.S4_1_0_3.rule10_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule10])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_1_0_3.rule10])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule10])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule10])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_0_3.rule10_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_3.rule10_real : OSR.Rubi.S4_1_0_3.rule10.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_3.rule10_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_0_3.rule10, OSR.Rubi.S4_1_0_3.rule10_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule10])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_1_0_3.rule10])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule10])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule10])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_0_3.rule10_nondegenerate_real

theorem OSR.Rubi.S4_1_0_3.rule14_fractional_real : OSR.Rubi.S4_1_0_3.rule14.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_3.rule14_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_3.rule14, OSR.Rubi.S4_1_0_3.rule14_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_3.rule14_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_3.rule14_real : OSR.Rubi.S4_1_0_3.rule14.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_3.rule14_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_3.rule14, OSR.Rubi.S4_1_0_3.rule14_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_3.rule14_nondegenerate_real

theorem OSR.Rubi.S4_1_0_3.rule8_fractional_complex : OSR.Rubi.S4_1_0_3.rule8.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_3.rule8_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_0_3.rule8, OSR.Rubi.S4_1_0_3.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_1_0_3.rule8])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule8])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule8])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_0_3.rule8_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_3.rule8_fractional_real : OSR.Rubi.S4_1_0_3.rule8.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_3.rule8_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_0_3.rule8, OSR.Rubi.S4_1_0_3.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_1_0_3.rule8])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule8])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule8])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_0_3.rule8_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_3.rule8_real : OSR.Rubi.S4_1_0_3.rule8.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_3.rule8_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_0_3.rule8, OSR.Rubi.S4_1_0_3.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S4_1_0_3.rule8])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule8])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule8])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_0_3.rule8_nondegenerate_real

theorem OSR.Rubi.S4_1_0_3.rule9_fractional_complex : OSR.Rubi.S4_1_0_3.rule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_3.rule9_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_0_3.rule9, OSR.Rubi.S4_1_0_3.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule9])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S4_1_0_3.rule9])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule9])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_0_3.rule9_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_3.rule9_fractional_real : OSR.Rubi.S4_1_0_3.rule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_3.rule9_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_0_3.rule9, OSR.Rubi.S4_1_0_3.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule9])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S4_1_0_3.rule9])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule9])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_0_3.rule9_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_3.rule9_real : OSR.Rubi.S4_1_0_3.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_3.rule9_nondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [OSR.Rubi.S4_1_0_3.rule9, OSR.Rubi.S4_1_0_3.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule9])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S4_1_0_3.rule9])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule9])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_1_0_3.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_0_3.rule9_nondegenerate_real

theorem OSR.Rubi.S4_1_0_3.rule2_real : OSR.Rubi.S4_1_0_3.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_0_3.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_3.rule2, OSR.Rubi.S4_1_0_3.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_3.rule2_nondegenerate_real

theorem OSR.Rubi.S4_1_0_3.rule5_fractional_complex : OSR.Rubi.S4_1_0_3.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_3.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_3.rule5, OSR.Rubi.S4_1_0_3.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_3.rule5_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_3.rule5_fractional_real : OSR.Rubi.S4_1_0_3.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_3.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_3.rule5, OSR.Rubi.S4_1_0_3.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_3.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_0_3.rule6_fractional_complex : OSR.Rubi.S4_1_0_3.rule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_0_3.rule6_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_3.rule6, OSR.Rubi.S4_1_0_3.rule6_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_3.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_0_3.rule6_fractional_real : OSR.Rubi.S4_1_0_3.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_0_3.rule6_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_0_3.rule6, OSR.Rubi.S4_1_0_3.rule6_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_0_3.rule6_nondegenerate_fractional_real

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi.S4_1_0_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 4.1.0.3 #7: lowering `m` by 2. -/
theorem r4103c7_holdsF [CharZero 𝕜] (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule7.conditions
      rule7.body
      rule7.result rule7.integrals := by
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hm, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m + -1 = 0 := fun h => hm (by linear_combination h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_interp_csc_linear trig tri.2.2.1 e f t hs0
  refine ((((((K.hasDerivAt_comp' (f := fun v => a * I.fn Op1.csc (e + f * v)) hb2m.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hb4m.self_of_nhds (hse.const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_one _ hb40, K.pow_add_neg_two _ hb20]
  generalize P.pow (a * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn Op1.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + -1 = w1 at *
  field_simp
  subst hw1
  clear hm hn2 hg1 hb20 hb40 hb2c hb4c tri hc0 hs0
  grind

theorem rule7_fractional_real : rule7.HoldsF .real :=
  r4103c7_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rule7_fractional_complex : rule7.HoldsF .complex :=
  r4103c7_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule13)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hp1 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := m + -1 * 1) (r := P.pow (a * (I.sin
      (e + f * x))⁻¹) m * (a * (I.sin (e + f * x))⁻¹)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + 1) (r := P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹)) 1 1 H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show a * (I.sin (e + f * x))⁻¹ = a * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hc1 : PowerIs P (a ^ 2) (m + -1 * 1) _ := (PowerIs.of (Mo.sq (m + -1 * 1) (u :=
      a) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerIs P (a * I.sin (e + f * x)) (m + -1 * 1) ((P.pow (a * (I.sin (e + f * x))⁻¹) m *
      (a * (I.sin (e + f * x))⁻¹)⁻¹)⁻¹ * P.pow (a ^ 2) (m + -1 * 1)) := (Mo.mul
      (Mo.inv hp1) hc1).congr (by
      have hz0 : a ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.csc_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp3 := L.shift (v := a * I.sin (e + f * x)) (e := m + -1 * 1) (r := (P.pow (a * (I.sin
      (e + f * x))⁻¹) m * (a * (I.sin (e + f * x))⁻¹)⁻¹)⁻¹ * P.pow (a ^ 2)
      (m + -1 * 1)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx2 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3)
  have hn4 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show b * (I.cos (e + f * x))⁻¹ = b * (1 / I.cos (e + f * x)) by
        (generalize I.cos (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hc2 : PowerIs P (b ^ 2) (n + 1) _ := (PowerIs.of (Mo.sq (n + 1) (u := b) hn4)).congr
      (by first | ring1 | (field_simp <;> ring))
  have hm2 : PowerIs P (b * I.cos (e + f * x)) (n + 1) ((P.pow (b * (I.cos (e + f * x))⁻¹) n * (b *
      (I.cos (e + f * x))⁻¹))⁻¹ * P.pow (b ^ 2) (n + 1)) := (Mo.mul (Mo.inv hp2) hc2).congr
      (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3); have hz1 : b ≠ 0 :=
        hn4; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := b * I.cos (e + f * x)) (e := n + 1) (r := (P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹))⁻¹ * P.pow (b ^ 2) (n + 1)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := m + -1 * 1 + -1) (r := P.pow (a *
      (I.sin (e + f * x))⁻¹) m * ((a * (I.sin (e + f * x))⁻¹) ^ 2)⁻¹) 1 (-2) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + 1 + -1) (r := P.pow (b * (I.cos
      (e + f * x))⁻¹) n) 1 0 H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp7 := L.shift (v := a * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := (P.pow (a * (I.sin
      (e + f * x))⁻¹) m * (a * (I.sin (e + f * x))⁻¹)⁻¹)⁻¹ * P.pow (a ^ 2) (m + -1 * 1) *
      (a * I.sin (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.shift (v := b * I.cos (e + f * x)) (e := n + 1 + -1) (r := (P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹))⁻¹ * P.pow (b ^ 2) (n + 1) * (b * I.cos
      (e + f * x))⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp9 := L.shift (v := a * I.sin (e + f * x)) (e := -1 * m) (r := ((P.pow (a * (I.sin
      (e + f * x))⁻¹) m * (a * (I.sin (e + f * x))⁻¹)⁻¹)⁻¹ * P.pow (a ^ 2) (m + -1 * 1))⁻¹ *
      (a * I.sin (e + f * x))⁻¹) (-1) (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp10 := L.shift (v := b * I.cos (e + f * x)) (e := -1 * n) (r := ((P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹))⁻¹ * P.pow (b ^ 2) (n + 1))⁻¹ * (b * I.cos
      (e + f * x))) (-1) 1 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, and_true]
  have hn7 : b ^ 2 ≠ 0 := by
    rw [show b ^ 2 = b ^ 2 by ring]
    exact pow_ne_zero _ hn4
  refine ⟨⟨hp9.1, hp10.1⟩, ⟨⟨⟨⟨⟨hn7, H1, hp1.1⟩, H3, hp2.1⟩, hp3.1⟩, hp4.1⟩,
      fun _ => FnDeriv.csc L.fn H1 rfl, fun _ => FnDeriv.sec L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hc3 : PowerIs P (a ^ 2) (m + -1 * 1) _ := (PowerIs.of (Mo.sq (m + -1 * 1) (u :=
      a) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm3 : PowerIs P (a ^ 2) (m + -1 * 1) (P.pow (a ^ 2) (m + -1 * 1)) := hc3.congr
      (by have hz0 : a ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp11 := L.shift (v := a ^ 2) (e := m + -1 * 1) (r := P.pow (a ^ 2)
      (m + -1 * 1)) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hc4 : PowerIs P (b ^ 2) (n + 1) _ := (PowerIs.of (Mo.sq (n + 1) (u := b) hn4)).congr
      (by first | ring1 | (field_simp <;> ring))
  have hm4 : PowerIs P (b ^ 2) (n + 1) (P.pow (b ^ 2) (n + 1)) := hc4.congr (by
      have hz0 : b ≠ 0 := hn4; first | ring1 | (field_simp <;> ring))
  have hp12 := L.shift (v := b ^ 2) (e := n + 1) (r := P.pow (b ^ 2) (n + 1)) 1 0 hm4.1 rfl
      (by push_cast; ring) (by
          rw [hm4.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (a ^ 2) (m + -1 * 1) ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (a * (I.sin (e + f * x))⁻¹) m ≠ 0 := (L.pow_ne H2)
  have hx5 : P.pow (b ^ 2) (n + 1) ≠ 0 := (L.pow_ne hc2.1)
  have hx6 : P.pow (b * (I.cos (e + f * x))⁻¹) n ≠ 0 := (L.pow_ne H4)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (a * X1⁻¹) m = X3 at *
  generalize P.pow (b * X2⁻¹) n = X4 at *
  generalize P.pow (a ^ 2) (m + -1 * 1) = X5 at *
  generalize P.pow (b ^ 2) (n + 1) = X6 at *
  field_simp
  ring

theorem rule13_fractional_real : rule13.HoldsF .real := rule13_reduction Laws.real .real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule11_nondegenerate : CRule := { rule11 with
  id := rule11.id ++ "_nondegenerate"
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0), .or (.int (.var "n")) (.gt
      (.app2 .mul (.var "a") (.var "b")) (.int 0)), .or (.int (.var "n")) (.nint (.var "m"))] }

theorem rule11_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions rule11_nondegenerate.body
        rule11_nondegenerate.result rule11_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule11_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule11_nondegenerate, rule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨hq1, Ho1, Ho2⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hp1 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := n) (r := (P.pow (a * (I.sin
      (e + f * x))⁻¹) (-n))⁻¹) (-1) 0 H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3)
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show b * (I.cos (e + f * x))⁻¹ = b * (1 / I.cos (e + f * x)) by
        (generalize I.cos (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : 1 / b ≠ 0 := by
    rw [show 1 / b = (1) / (b) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hx2 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn3 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show a * (I.sin (e + f * x))⁻¹ = a * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn4 : a * b ≠ 0 := by
    rw [show a * b = a * b by ring]
    exact mul_ne_zero (hn3) (hn1)
  have hc1 : PowerIs P (a / b) n _ := Mo.const Ho1 (1 / b) hn2 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hm1 : PowerIs P (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) n ((P.pow (a * (I.sin
      (e + f * x))⁻¹) (-n))⁻¹⁻¹ * (P.pow (b * (I.cos (e + f * x))⁻¹) n * P.pow (a / b) n)) :=
      (Mo.mul (Mo.inv hp1) (Mo.mul (PowerIs.of H4) hc1)).congr (by
      have hz0 : a ≠ 0 := hn3; have hz1 : b ≠ 0 := hn1; have hz2 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.csc_ne _ H1); have hz3 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3); first | ring1 |
        (field_simp <;> ring))
  have hp2 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := n) (r := (P.pow (a *
      (I.sin (e + f * x))⁻¹) (-n))⁻¹⁻¹ * (P.pow (b * (I.cos (e + f * x))⁻¹) n * P.pow
      (a / b) n)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := (-n) + -1) (r := P.pow (a * (I.sin
      (e + f * x))⁻¹) (-n) * (a * (I.sin (e + f * x))⁻¹)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + -1) (r := P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := n + -1) (r := (P.pow
      (a * (I.sin (e + f * x))⁻¹) (-n))⁻¹⁻¹ * (P.pow (b * (I.cos (e + f * x))⁻¹) n * P.pow
      (a / b) n) * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨(L.fn.tan_of _ (L.fn.sec_ne _ H3)), hp2.1⟩, ⟨⟨⟨⟨H1, H2⟩, H3, H4⟩, ⟨(L.fn.tan_of _
      (L.fn.sec_ne _ H3)), hp2.1⟩, mul_ne_zero (inv_ne_zero (inv_ne_zero ((L.pow_ne H2))))
      (mul_ne_zero ((L.pow_ne H4)) ((L.pow_ne hc1.1)))⟩, ⟨fun _ => FnDeriv.csc L.fn H1 rfl,
      fun _ => FnDeriv.sec L.fn H3 rfl⟩, fun _ => FnDeriv.tan L.fn (L.fn.tan_of _
      (L.fn.sec_ne _ H3)) rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (a / b) n _ := Mo.const Ho1 (1 / b) hn2 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hm2 : PowerIs P (a / b) n (P.pow (a / b) n) := hc2.congr (by
      have hz0 : b ≠ 0 := hn1; have hz1 : a ≠ 0 := hn3; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := a / b) (e := n) (r := P.pow (a / b) n) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (a / b) n ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (a * (I.sin (e + f * x))⁻¹) (-n) ≠ 0 := (L.pow_ne H2)
  have hx5 : P.pow (b * (I.cos (e + f * x))⁻¹) n ≠ 0 := (L.pow_ne H4)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (a * X1⁻¹) (-n) = X3 at *
  generalize P.pow (b * X2⁻¹) n = X4 at *
  generalize P.pow (a / b) n = X5 at *
  field_simp
  ring

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real :=
    rule11_nondegenerate_reduction Laws.real .real

end

end OSR.Rubi.S4_1_0_3
