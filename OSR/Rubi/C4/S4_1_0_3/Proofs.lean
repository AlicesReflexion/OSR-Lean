module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp45ElementaryPowers
public import OSR.Handoff.Lp46ElementarySlopes
public import OSR.Handoff.NextInvSupport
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
public import OSR.Toolkit.LocalSimp.FinalTrigPowers4103R2
public import OSR.Toolkit.LocalSimp.Lp46ElementaryProducts
public import OSR.Toolkit.LocalSimp.Lp46ElementaryWitnesses
public import OSR.Toolkit.LocalSimp.Lp47ElementaryPowers
public import OSR.Toolkit.LocalSimp.Lp47ElementaryRepairs
public import OSR.Toolkit.LocalSimp.Lp47ElementaryWitnesses
public import OSR.Toolkit.Lp46ElementaryWitnesses
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4StatedVariantProofs
public import OSR.Toolkit.Section4_1_1

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_0_3

section
attribute [local simp] _root_.OSR.Toolkit.finalTrigPowers4103R2_rdTwo _root_.OSR.Toolkit.finalTrigPowers4103R2_rdNeg _root_.OSR.Toolkit.finalTrigPowers4103R2_rd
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
attribute [local simp] _root_.OSR.Toolkit.finalTrigPowers4103R2_rdTwo _root_.OSR.Toolkit.finalTrigPowers4103R2_rdNeg _root_.OSR.Toolkit.finalTrigPowers4103R2_rd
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

def rule7_nondegenerate : CRule := { rule7 with
  id := rule7.id ++ "_nondegenerate"
  conditions := rule7.conditions ++ [.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp46ElementaryProducts_intZ _root_.OSR.Toolkit.lp46ElementaryProducts_intTh _root_.OSR.Toolkit.lp46ElementaryProducts_intT _root_.OSR.Toolkit.lp46ElementaryProducts_intS _root_.OSR.Toolkit.lp46ElementaryProducts_intO _root_.OSR.Toolkit.lp46ElementaryProducts_intM6 _root_.OSR.Toolkit.lp46ElementaryProducts_intM4 _root_.OSR.Toolkit.lp46ElementaryProducts_intM3 _root_.OSR.Toolkit.lp46ElementaryProducts_intM2 _root_.OSR.Toolkit.lp46ElementaryProducts_intM1 _root_.OSR.Toolkit.lp46ElementaryProducts_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule7_nondegenerate,rule7,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule7_nondegenerate,rule7,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound0 := gs _ (show rule7.conditions[0]! ∈ rule7_nondegenerate.conditions by simp [rule7,rule7_nondegenerate])
  norm_num [rule7,Cond.Holds,Defined,eval,Interp.real] at bound0
  have bound3 := gs _ (show rule7.conditions[3]! ∈ rule7_nondegenerate.conditions by simp [rule7,rule7_nondegenerate])
  norm_num [rule7,Cond.Holds,Defined,eval,Interp.real] at bound3
  have hscale := gs _ (show (.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0))) ∈ rule7_nondegenerate.conditions by simp [rule7,rule7_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule7_nondegenerate.conditions by simp [rule7,rule7_nondegenerate])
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
  have bnd : 1 < m := by rw [em] at bound0; exact_mod_cast bound0
  have point (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) rule7.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m<0 → (env "a"*Fn.csc (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Fn.sec (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule7_nondegenerate,rule7,Defined,eval,Interp.real,recEnv,hm,hn] at src
    refine ⟨by tauto,by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have beforeShift (v:ℝ) (src : Defined Interp.real (Function.update env "x" v) rule7.body)
      (neg : n-1 < 0) : (env "b"*Fn.sec (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    by_cases h : n=0
    · have hscale' := hscale.resolve_right (by rw [en,h]; simp)
      exact mul_ne_zero hscale' (by simp [Fn.sec,H.2.1])
    · exact H.2.2.2 (by omega)
  have pair := point t source.self_of_nhds
  have nzExp : env "m"+(-1) ≠ 0 := by rw [em]; exact_mod_cast (show m+(-1)≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule7,rule7_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule7_nondegenerate,rule7,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have prev := beforeShift v hv
    norm_num [rule7_nondegenerate,rule7,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rule7.integrals[0]! ∈ rule7_nondegenerate.integrals by simp [rule7,rule7_nondegenerate])
    norm_num [rule7_nondegenerate,rule7,Defined,eval,Interp.real,recEnv,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Lp46Elementary.cscSlope phase (env "a") pair.1
    have v := OSR.Lp45Elementary.secSlope phase (env "b") pair.2.1
    have up := OSR.Lp45Elementary.powerSlope u (m+(-1)) (fun h => False.elim (by omega))
    have vp := OSR.Lp45Elementary.powerSlope v (n+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
    have explicit := (((up.const_mul (-(env "a")*(env "b"))).mul vp).mul_const (((env "f")*((env "m")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "a")^2*((env "m")+(env "n")+(-2))*((env "m")+(-1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · push_cast
      have stepm3 := OSR.Lp41ShiftedPower.next (env "a"*Fn.csc (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show (m+(-2))+1=(m+(-1)) by omega] at stepm3
      have stepm4 := OSR.Lp41ShiftedPower.next (env "a"*Fn.csc (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show (m+(-1))+1=m by omega] at stepm4
      have stepn4 := OSR.Lp41ShiftedPower.next (env "b"*Fn.sec (env "e"+env "f"*t)) (n+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
      rw [show (n+(-1))+1=n by omega] at stepn4
      simp only [stepn4,stepm4,stepm3]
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

def rule8_nondegenerate : CRule := { rule8 with
  id := rule8.id ++ "_nondegenerate"
  conditions := rule8.conditions ++ [.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp46ElementaryProducts_intZ _root_.OSR.Toolkit.lp46ElementaryProducts_intTh _root_.OSR.Toolkit.lp46ElementaryProducts_intT _root_.OSR.Toolkit.lp46ElementaryProducts_intS _root_.OSR.Toolkit.lp46ElementaryProducts_intO _root_.OSR.Toolkit.lp46ElementaryProducts_intM6 _root_.OSR.Toolkit.lp46ElementaryProducts_intM4 _root_.OSR.Toolkit.lp46ElementaryProducts_intM3 _root_.OSR.Toolkit.lp46ElementaryProducts_intM2 _root_.OSR.Toolkit.lp46ElementaryProducts_intM1 _root_.OSR.Toolkit.lp46ElementaryProducts_intF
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
  conditions := rule9.conditions ++ [.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp46ElementaryProducts_intZ _root_.OSR.Toolkit.lp46ElementaryProducts_intTh _root_.OSR.Toolkit.lp46ElementaryProducts_intT _root_.OSR.Toolkit.lp46ElementaryProducts_intS _root_.OSR.Toolkit.lp46ElementaryProducts_intO _root_.OSR.Toolkit.lp46ElementaryProducts_intM6 _root_.OSR.Toolkit.lp46ElementaryProducts_intM4 _root_.OSR.Toolkit.lp46ElementaryProducts_intM3 _root_.OSR.Toolkit.lp46ElementaryProducts_intM2 _root_.OSR.Toolkit.lp46ElementaryProducts_intM1 _root_.OSR.Toolkit.lp46ElementaryProducts_intF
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
  conditions := rule10.conditions ++ [.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp46ElementaryProducts_intZ _root_.OSR.Toolkit.lp46ElementaryProducts_intTh _root_.OSR.Toolkit.lp46ElementaryProducts_intT _root_.OSR.Toolkit.lp46ElementaryProducts_intS _root_.OSR.Toolkit.lp46ElementaryProducts_intO _root_.OSR.Toolkit.lp46ElementaryProducts_intM6 _root_.OSR.Toolkit.lp46ElementaryProducts_intM4 _root_.OSR.Toolkit.lp46ElementaryProducts_intM3 _root_.OSR.Toolkit.lp46ElementaryProducts_intM2 _root_.OSR.Toolkit.lp46ElementaryProducts_intM1 _root_.OSR.Toolkit.lp46ElementaryProducts_intF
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
attribute [local simp] _root_.OSR.Toolkit.lp46ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp46ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp46ElementaryWitnesses_intT _root_.OSR.Toolkit.lp46ElementaryWitnesses_intS _root_.OSR.Toolkit.lp46ElementaryWitnesses_intO _root_.OSR.Toolkit.lp46ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp46ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp46ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp46ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp46ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp46ElementaryWitnesses_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem r4103c7_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule7.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule7.conditions[1]! ∈ rule7.conditions by simp [rule7])
  norm_num [rule7, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4103c7_n_binder (env : String → ℝ) (guards : ∀ g ∈ rule7.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rule7.conditions[2]! ∈ rule7.conditions by simp [rule7])
  norm_num [rule7, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

theorem r4103c7_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule7.conditions ++ extra) rule7.body rule7.result rule7.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule7.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule7.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := Toolkit.lp46ElementaryWitnesses_one_defined rule7.body rule7.result rule7.integrals[0]!.2 _ valid env gs t source
  norm_num [rule7, Defined, eval, Interp.real,recEnv] at h
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule7_counterexample_real : ¬ rule7.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then 1 else 1
  intro valid
  have gs : ∀ c ∈ rule7.conditions ++ [],c.Holds .real env := by norm_num [rule7,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule7.body := by
    filter_upwards with v
    norm_num [rule7,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have bad := r4103c7_frequency_necessary [] valid env gs 0 src
  simp [env] at bad

theorem r4103c7_drop_scale : ¬ AntiderivRecHolds .real "x"
    (rule7.conditions ++ [.ne (.var "f") (.int 0)]) rule7.body rule7.result rule7.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "m" then 2 else if s = "n" then 0 else if s = "b" then 0 else 1
  intro valid
  have gs : ∀ c ∈ rule7.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [rule7,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule7.body := by
    have s : ContinuousAt (fun x:ℝ => Real.sin (Real.pi/4+x)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    have c : ContinuousAt (fun x:ℝ => Real.cos (Real.pi/4+x)) 0 := by fun_prop
    have c0 : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    filter_upwards [s.eventually_ne s0,c.eventually_ne c0] with v sv cv
    norm_num [rule7,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four,sv,cv]
  have bad := Toolkit.r4103c7_scale_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at bad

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

theorem r4103c8_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule8.conditions ++ extra) rule8.body rule8.result rule8.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule8.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule8.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := Toolkit.lp46ElementaryWitnesses_one_defined rule8.body rule8.result rule8.integrals[0]!.2 _ valid env gs t source
  norm_num [rule8, Defined, eval, Interp.real,recEnv] at h
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule8_counterexample_real : ¬ rule8.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 1 else if s = "n" then 2 else 1
  intro valid
  have gs : ∀ c ∈ rule8.conditions ++ [],c.Holds .real env := by norm_num [rule8,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule8.body := by
    filter_upwards with v
    norm_num [rule8,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have bad := r4103c8_frequency_necessary [] valid env gs 0 src
  simp [env] at bad

theorem r4103c8_drop_scale : ¬ AntiderivRecHolds .real "x"
    (rule8.conditions ++ [.ne (.var "f") (.int 0)]) rule8.body rule8.result rule8.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "m" then 0 else if s = "n" then 2 else if s = "a" then 0 else 1
  intro valid
  have gs : ∀ c ∈ rule8.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [rule8,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule8.body := by
    have s : ContinuousAt (fun x:ℝ => Real.sin (Real.pi/4+x)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    have c : ContinuousAt (fun x:ℝ => Real.cos (Real.pi/4+x)) 0 := by fun_prop
    have c0 : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    filter_upwards [s.eventually_ne s0,c.eventually_ne c0] with v sv cv
    norm_num [rule8,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four,sv,cv]
  have bad := Toolkit.r4103c8_scale_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at bad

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

theorem r4103c9_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule9.conditions ++ extra) rule9.body rule9.result rule9.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule9.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule9.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := Toolkit.lp46ElementaryWitnesses_one_defined rule9.body rule9.result rule9.integrals[0]!.2 _ valid env gs t source
  norm_num [rule9, Defined, eval, Interp.real,recEnv] at h
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule9_counterexample_real : ¬ rule9.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then -2 else if s = "n" then 1 else 1
  intro valid
  have gs : ∀ c ∈ rule9.conditions ++ [],c.Holds .real env := by norm_num [rule9,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule9.body := by
    filter_upwards with v
    norm_num [rule9,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have bad := r4103c9_frequency_necessary [] valid env gs 0 src
  simp [env] at bad

theorem r4103c9_drop_scale : ¬ AntiderivRecHolds .real "x"
    (rule9.conditions ++ [.ne (.var "f") (.int 0)]) rule9.body rule9.result rule9.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "m" then -2 else if s = "n" then 0 else if s = "b" then 0 else 1
  intro valid
  have gs : ∀ c ∈ rule9.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [rule9,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule9.body := by
    have s : ContinuousAt (fun x:ℝ => Real.sin (Real.pi/4+x)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    have c : ContinuousAt (fun x:ℝ => Real.cos (Real.pi/4+x)) 0 := by fun_prop
    have c0 : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    filter_upwards [s.eventually_ne s0,c.eventually_ne c0] with v sv cv
    norm_num [rule9,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four,sv,cv]
  have bad := Toolkit.r4103c9_scale_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at bad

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

theorem r4103c10_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule10.conditions ++ extra) rule10.body rule10.result rule10.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule10.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule10.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := Toolkit.lp46ElementaryWitnesses_one_defined rule10.body rule10.result rule10.integrals[0]!.2 _ valid env gs t source
  norm_num [rule10, Defined, eval, Interp.real,recEnv] at h
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule10_counterexample_real : ¬ rule10.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 1 else if s = "n" then -2 else 1
  intro valid
  have gs : ∀ c ∈ rule10.conditions ++ [],c.Holds .real env := by norm_num [rule10,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule10.body := by
    filter_upwards with v
    norm_num [rule10,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have bad := r4103c10_frequency_necessary [] valid env gs 0 src
  simp [env] at bad

theorem r4103c10_drop_scale : ¬ AntiderivRecHolds .real "x"
    (rule10.conditions ++ [.ne (.var "f") (.int 0)]) rule10.body rule10.result rule10.integrals := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 1 else if s = "m" then 0 else if s = "n" then -2 else if s = "a" then 0 else 1
  intro valid
  have gs : ∀ c ∈ rule10.conditions ++ [.ne (.var "f") (.int 0)],c.Holds .real env := by norm_num [rule10,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule10.body := by
    have s : ContinuousAt (fun x:ℝ => Real.sin (Real.pi/4+x)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    have c : ContinuousAt (fun x:ℝ => Real.cos (Real.pi/4+x)) 0 := by fun_prop
    have c0 : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    filter_upwards [s.eventually_ne s0,c.eventually_ne c0] with v sv cv
    norm_num [rule10,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four,sv,cv]
  have bad := Toolkit.r4103c10_scale_necessary [.ne (.var "f") (.int 0)] valid env gs 0 src
  simp [env] at bad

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

theorem r4511c20_drop_scale : ¬ AntiderivRecHolds .real "x"
    (S4_5_1_1.rule20.conditions ++ [.ne (.var "d") (.int 0)]) S4_5_1_1.rule20.body S4_5_1_1.rule20.result S4_5_1_1.rule20.integrals := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 1 else if s = "n" then -2 else if s = "a" then 0 else 1
  intro valid
  have gs : ∀ c ∈ S4_5_1_1.rule20.conditions ++ [.ne (.var "d") (.int 0)],c.Holds .real env := by norm_num [S4_5_1_1.rule20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) S4_5_1_1.rule20.body := by
    have s : ContinuousAt (fun x:ℝ => Real.sin (Real.pi/2+x)) 0 := by fun_prop
    have s0 : Real.sin (Real.pi/2+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    filter_upwards [s.eventually_ne s0] with v sv
    norm_num [S4_5_1_1.rule20,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.sin_pi_div_four,Real.cos_pi_div_four,sv]
  have bad := Toolkit.r4511c20_scale_necessary [.ne (.var "d") (.int 0)] valid env gs 0 src
  simp [env] at bad

end

section
attribute [local simp] _root_.OSR.Toolkit.lp47ElementaryRepairs_intZ _root_.OSR.Toolkit.lp47ElementaryRepairs_intTh _root_.OSR.Toolkit.lp47ElementaryRepairs_intT _root_.OSR.Toolkit.lp47ElementaryRepairs_intS _root_.OSR.Toolkit.lp47ElementaryRepairs_intO _root_.OSR.Toolkit.lp47ElementaryRepairs_intM6 _root_.OSR.Toolkit.lp47ElementaryRepairs_intM4 _root_.OSR.Toolkit.lp47ElementaryRepairs_intM3 _root_.OSR.Toolkit.lp47ElementaryRepairs_intM2 _root_.OSR.Toolkit.lp47ElementaryRepairs_intM1 _root_.OSR.Toolkit.lp47ElementaryRepairs_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rule14_nondegenerate : CRule := { rule14 with
  id := rule14.id ++ "_nondegenerate"
  conditions := rule14.conditions ++ [(.ne (.var "a") (.int 0)), (.ne (.var "b") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp47ElementaryPowers_intZ _root_.OSR.Toolkit.lp47ElementaryPowers_intTh _root_.OSR.Toolkit.lp47ElementaryPowers_intT _root_.OSR.Toolkit.lp47ElementaryPowers_intS _root_.OSR.Toolkit.lp47ElementaryPowers_intO _root_.OSR.Toolkit.lp47ElementaryPowers_intM6 _root_.OSR.Toolkit.lp47ElementaryPowers_intM4 _root_.OSR.Toolkit.lp47ElementaryPowers_intM3 _root_.OSR.Toolkit.lp47ElementaryPowers_intM2 _root_.OSR.Toolkit.lp47ElementaryPowers_intM1 _root_.OSR.Toolkit.lp47ElementaryPowers_intF _root_.OSR.Toolkit.lp47ElementaryPowers_cintZ _root_.OSR.Toolkit.lp47ElementaryPowers_cintTh _root_.OSR.Toolkit.lp47ElementaryPowers_cintT _root_.OSR.Toolkit.lp47ElementaryPowers_cintS _root_.OSR.Toolkit.lp47ElementaryPowers_cintO _root_.OSR.Toolkit.lp47ElementaryPowers_cintM6 _root_.OSR.Toolkit.lp47ElementaryPowers_cintM4 _root_.OSR.Toolkit.lp47ElementaryPowers_cintM3 _root_.OSR.Toolkit.lp47ElementaryPowers_cintM2 _root_.OSR.Toolkit.lp47ElementaryPowers_cintM1 _root_.OSR.Toolkit.lp47ElementaryPowers_cintF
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
attribute [local simp] _root_.OSR.Toolkit.lp47ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp47ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp47ElementaryWitnesses_intT _root_.OSR.Toolkit.lp47ElementaryWitnesses_intS _root_.OSR.Toolkit.lp47ElementaryWitnesses_intO _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intF _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintZ _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintTh _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintT _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintS _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintO _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM6 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM4 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM3 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM2 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM1 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule14_counterexample_real : ¬ rule14.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 0 else if s = "n" then 0 else if s = "b" then 0 else 1
  intro valid
  have gs : ∀ c ∈ rule14.conditions,c.Holds .real env := by norm_num [rule14,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule14.body := by
    filter_upwards with y
    norm_num [rule14,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  let H := rule14.integrals[0]!.2
  let k := eval .real (Function.update env "x" 0) H
  have slope : ∀ i ∈ rule14.integrals,HasDerivAt (fun v:ℝ => k*v) (eval .real (Function.update env "x" 0) i.2) 0 := by
    intro i hi
    simp only [rule14,List.mem_singleton] at hi
    subst i
    simpa [k,H,rule14] using (hasDerivAt_id' 0).const_mul k
  have bad := ((valid env gs 0 src).2 (fun _ x => k*x) slope).1.self_of_nhds
  norm_num [rule14,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,recEnv] at bad

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at f = -1/2, m = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi4103r1_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule1_counterexample_real : ¬ rule1.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule1.conditions rule1.body rule1.result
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
  refine not_antiderivHoldsUnder (fun s => if s = "f" then ((-1 : ℝ) / 2) else if s = "m" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule1, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule1, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | norm_num)) ?_
  · simp [rule1, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule1, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at e = 3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi4103r2_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule2_counterexample_real : ¬ rule2.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule2.conditions rule2.body rule2.result rule2.integrals rule2.substs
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
  refine not_antiderivSubstHolds_result (fun s => if s = "e" then (3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule2.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "e" then (3 : ℝ) else 0) "x"
      (substAt Interp.real (fun s => if s = "e" then (3 : ℝ) else 0) rule2.substs "x" h (1 : ℝ))))).getD 0)) ?_ ?_
  · simp [rule2, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, substEnv, substAt, List.lookup] at h

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 4.1.0.3 #4 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule4_fractional_counterexample_real : ¬rule4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule4 h (by simp [rule4, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [rule4])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule4, h0, h0.ne', pow_pos h0 2])
  real_defined [rule4] at hΦ

/-- 4.1.0.3 #5 fails over `ℝ` at `f = 0`, `m = 3`, `n = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule5_fractional_counterexample_real : ¬rule5.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule5 h (by simp [rule5, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 3 else if s = "n" then -2 else 1)
    (by real_defined [rule5])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule5, h0, h0.ne', pow_pos h0 2])
  real_defined [rule5] at hΦ

/-- 4.1.0.3 #6 fails over `ℝ` at `f = 0`, `m = -3`, `n = 4`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule6_fractional_counterexample_real : ¬rule6.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule6 h (by simp [rule6, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -3 else if s = "n" then 4 else 1)
    (by real_defined [rule6])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule6, h0, h0.ne', pow_pos h0 2])
  real_defined [rule6] at hΦ

/-- 4.1.0.3 #3 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule3_fractional_counterexample_real : ¬rule3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule3 h (by simp [rule3, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [rule3])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule3, h0, h0.ne', pow_pos h0 2])
  real_defined [rule3] at hΦ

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
    conditions := rule5.conditions ++ [.ne (.var "f") (.int 0)] }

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
    ((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_csc_d fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hd4.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_sec_d fc hbc0) (((hasDerivAt_id' t).const_mul _).const_add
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
  rubi4103r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real S4.section4StatedVariantProofs_real_ord

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF
  .complex :=
  rubi4103r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    S4.section4StatedVariantProofs_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi4103r6` with the condition `f ≠ 0`. -/
def rule6_nondegenerate : CRule :=
  { rule6 with
    id := rule6.id ++ "_nondegenerate"
    conditions := rule6.conditions ++ [.ne (.var "f") (.int 0)] }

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
    ((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_csc_d fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hd4.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_sec_d fc hbc0) (((hasDerivAt_id' t).const_mul _).const_add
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
  rubi4103r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real S4.section4StatedVariantProofs_real_ord

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF
  .complex :=
  rubi4103r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    S4.section4StatedVariantProofs_complex_ord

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

/-- 4.1.0.3 #7: lowering `m` by 2. -/
theorem r4103c7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
      rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.section4_1_1_hasDerivAt_sec trig tri.2.1 e f t hc0
  have hcs' := Toolkit.section4_1_1_hasDerivAt_csc trig tri.2.2.1 e f t hs0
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
  clear hn1 hn2 hg1 hb20 hb40 hb2c hb4c hl1 tri hc0 hs0
  grind

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  r4103c7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.real_tri S4_1.section4_1_1_real_ord

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  r4103c7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.complex_tri
    S4_1.section4_1_1_complex_ord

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
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.section4_1_1_hasDerivAt_sec trig tri.2.1 e f t hc0
  have hcs' := Toolkit.section4_1_1_hasDerivAt_csc trig tri.2.2.1 e f t hs0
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
  r4103c8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.real_tri S4_1.section4_1_1_real_ord

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
  r4103c8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.complex_tri
    S4_1.section4_1_1_complex_ord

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
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.section4_1_1_hasDerivAt_sec trig tri.2.1 e f t hc0
  have hcs' := Toolkit.section4_1_1_hasDerivAt_csc trig tri.2.2.1 e f t hs0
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
  r4103c9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.real_tri S4_1.section4_1_1_real_ord

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  r4103c9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.complex_tri
    S4_1.section4_1_1_complex_ord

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
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.section4_1_1_hasDerivAt_sec trig tri.2.1 e f t hc0
  have hcs' := Toolkit.section4_1_1_hasDerivAt_csc trig tri.2.2.1 e f t hs0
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
  r4103c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.real_tri S4_1.section4_1_1_real_ord

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
  r4103c10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.complex_tri
    S4_1.section4_1_1_complex_ord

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
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
  have hc0 := right_ne_zero_of_mul hb30
  have hs0 := right_ne_zero_of_mul hb40
  have hse := Toolkit.section4_1_1_hasDerivAt_sec trig tri.2.1 e f t hc0
  have hcs' := Toolkit.section4_1_1_hasDerivAt_csc trig tri.2.2.1 e f t hs0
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
  r4103c14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.real_tri real_neg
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
  exact S4_1.half_complex (-k) (by push_cast; rw [← hk]; ring)

end

end OSR.Rubi.S4_1_0_3
