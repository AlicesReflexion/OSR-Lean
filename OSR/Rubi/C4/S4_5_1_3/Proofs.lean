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
public import OSR.Handoff.Lp46ElementarySlopes
public import OSR.Handoff.NextInvSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_5.Lemmas
public import OSR.Rubi.C4.S4_5_10.Stated
public import OSR.Rubi.C4.S4_5_11.Stated
public import OSR.Rubi.C4.S4_5_1_1.Stated
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rubi.C4.S4_5_1_3.Stated
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.FinalTrigPowers4513R3
public import OSR.Toolkit.LocalSimp.Lp41ElementaryAlgebra
public import OSR.Toolkit.LocalSimp.Lp47ElementaryPole
public import OSR.Toolkit.LocalSimp.Lp47ElementaryWitnesses
public import OSR.Toolkit.Lp61Cx1
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4_5_1

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_1_3

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_1_3_r3 with non-degeneracy conditions (numerically checked) -/
def rule4_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_3_r3_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int (-1)) (.var "x")) (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.int 1) (.var "x")) (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.pow (.var "x") (.app2 .add (.var "p") (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "e", "f", "m", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19095
  description := "RUBI 4.5.1.3 #3"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:3" "4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m#3"

end

section
attribute [local simp] _root_.OSR.Toolkit.finalTrigPowers4513R3_rdTwo _root_.OSR.Toolkit.finalTrigPowers4513R3_rdNeg _root_.OSR.Toolkit.finalTrigPowers4513R3_rd
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 OSR.NextInv Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real := by
  apply chain rule4_nondegenerate.body (rule4_nondegenerate.integrals[0]!).2 (rule4_nondegenerate.substs[0]!).2 (coefficient rule4_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  rcases hp : intValue? (env "p") with _|kp
  · have ht := hF.self_of_nhds
    rn [rule4_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,hp] at ht
  have ep := (intValue?_eq _ _).1 hp
  rcases hm : intValue? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rn [rule4_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,hm] at ht
  have em := (intValue?_eq _ _).1 hm
  have g0 := hc _ (show rule4_nondegenerate.conditions[0]! ∈ rule4_nondegenerate.conditions by simp [rule4_nondegenerate])
  rn [rule4_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,Cond.Holds,ep,em] at g0
  have g2 := hc _ (show rule4_nondegenerate.conditions[2]! ∈ rule4_nondegenerate.conditions by simp [rule4_nondegenerate])
  rn [rule4_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,Cond.Holds,ep,em] at g2
  obtain ⟨k,hk⟩ := g0
  have ek := (intValue?_eq _ _).1 hk
  have hmrel : kp-1=2*k := by
    have eq : (kp:ℝ)-1 = 2*(k:ℝ) := by linarith only [ek]
    exact_mod_cast eq
  let z := env "e"+env "f"*t
  have ht := hF.self_of_nhds
  rn [rule4_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,ep,em] at ht
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have si : Real.sin z≠0 := by tauto
  have hncos : kp<0 → Real.cos z≠0 := by tauto
  have nz := inv_ne_zero si
  have hp1 : intValue? ((kp:ℝ)+1)=some (kp+1) := (intValue?_eq _ _).2 (by push_cast; rfl)
  have v : km<0 → env "a"+env "b"*(Real.sin z)⁻¹≠0 := by tauto
  have nearV : km<0 → ∀ᶠ u in 𝓝 (Real.sin z)⁻¹, env "a"+env "b"*u≠0 := fun neg =>
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (v neg)
  have ident : (-1+(Real.sin z)⁻¹)*(1+(Real.sin z)⁻¹)=(Real.cos z*(Real.sin z)⁻¹)^2 := by
    field_simp [si]; linear_combination -(Real.sin_sq_add_cos_sq z)
  have factors (neg:k<0) : (-1+(Real.sin z)⁻¹)≠0 ∧ (1+(Real.sin z)⁻¹)≠0 := by
    apply mul_ne_zero_iff.mp
    rw [ident]
    exact pow_ne_zero _ (mul_ne_zero (hncos (by omega)) nz)
  have nearL : k<0 → ∀ᶠ u in 𝓝 (Real.sin z)⁻¹, -1+u≠0 := fun neg =>
    (continuousAt_const.add continuousAt_id).eventually_ne (factors neg).1
  have nearR : k<0 → ∀ᶠ u in 𝓝 (Real.sin z)⁻¹, 1+u≠0 := fun neg =>
    (continuousAt_const.add continuousAt_id).eventually_ne (factors neg).2
  have nearI := eventually_ne_nhds nz
  have nearZ : ∀ᶠ w in 𝓝 t, Real.sin (env "e"+env "f"*w)≠0 := by
    filter_upwards [hF] with w hw
    rn [rule4_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,ep,em] at hw
    tauto
  have ds := (Real.hasDerivAt_sin z).comp t dz
  have dzC := ds.inv (show (Real.sin ∘ fun x => env "e"+env "f"*x) t≠0 from si)
  rn [rule4_nondegenerate,Defined,eval,Interp.real,Fn.sec,Fn.csc,coefficient,ep,em,hk,hp1]
  refine ⟨g2,nearZ,⟨⟨⟨nearL,nearR⟩,nearV⟩,fun _ => nearI,nearI.mono fun _ h => zpow_ne_zero _ h⟩,_,dzC,?_⟩
  change Real.cos z^kp*_ = -((env "f")⁻¹*((-1+(Real.sin z)⁻¹)^k*(1+(Real.sin z)⁻¹)^k*_*(Real.sin z^(-1 + -kp))⁻¹)*(-(Real.cos z*(env "f"*1))/Real.sin z^2))
  rw [← mul_zpow, ident, ← zpow_natCast (Real.cos z*(Real.sin z)⁻¹) 2, ←zpow_mul, Nat.cast_ofNat, ←hmrel, mul_zpow,inv_zpow]
  have ca := predPower (x:=Real.cos z) (k:=kp) (fun hg => hncos (by omega))
  have sb : Real.sin z^(-1 + -kp) = (Real.sin z^(kp-1)*Real.sin z^2)⁻¹ := by
    rw [show (-1 + -kp) = -((kp-1)+2) by omega, zpow_neg,zpow_add₀ si]; simp
  rw [sb,inv_inv,ca]
  field_simp [si,g2,zpow_ne_zero (kp-1) si]

end

section
attribute [local simp] _root_.OSR.Toolkit.lp41ElementaryAlgebra_iZeroreal _root_.OSR.Toolkit.lp41ElementaryAlgebra_iZerocomplex _root_.OSR.Toolkit.lp41ElementaryAlgebra_iTworeal _root_.OSR.Toolkit.lp41ElementaryAlgebra_iTwocomplex _root_.OSR.Toolkit.lp41ElementaryAlgebra_iOnereal _root_.OSR.Toolkit.lp41ElementaryAlgebra_iOnecomplex _root_.OSR.Toolkit.lp41ElementaryAlgebra_iNegreal _root_.OSR.Toolkit.lp41ElementaryAlgebra_iNegcomplex _root_.OSR.Toolkit.lp41ElementaryAlgebra_iNegThreereal _root_.OSR.Toolkit.lp41ElementaryAlgebra_iNegThreecomplex
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule2_real : rule2.Holds .real := by
  apply S4.lp41ElementaryAlgebra_replace_one
  intro env guards t h
  norm_num [rule2, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨weight,hs,k,hk,hz⟩ := h
  have prod : env "b" + env "a" * Real.sin (env "e" + env "f" * t) = (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) * Real.sin (env "e" + env "f" * t) := by
    field_simp [hs]
    ring
  have hn := S4.numerator_iff hs prod hz
  refine ⟨⟨⟨weight,⟨k,hk,hn⟩⟩,⟨k,hk,fun _ => hs⟩,?_⟩,?_⟩
  · simpa [hk] using zpow_ne_zero k hs
  · simp only [hk]
    exact S4.scaled_div _ _ _ _ k hs prod

theorem rule1_real : rule1.Holds .real := by
  apply S4.lp41ElementaryAlgebra_replace_one
  intro env guards t h
  have gp := guards _ (show rule1.conditions[1]! ∈ rule1.conditions by simp [rule1])
  norm_num [rule1, Cond.Holds, Defined, eval, Interp.real] at gp
  norm_num [rule1, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨⟨p,hp,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "b" + env "a" * Real.sin (env "e" + env "f" * t) = (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) * Real.sin (env "e" + env "f" * t) := by
    field_simp [hs]
    ring
  have hn := S4.numerator_iff hs prod hz
  have pk : p = k := by simpa [gp,hp] using hk
  subst p
  refine ⟨⟨⟨hs,⟨k,hp,?_⟩⟩,⟨k,hk,hn⟩⟩,?_⟩
  · intro j
    rw [Real.cot_eq_cos_div_sin]
    exact div_ne_zero (weight j) hs
  · simp only [hk,hp,Real.cot_eq_cos_div_sin,div_zpow,prod,mul_zpow]
    field_simp [zpow_ne_zero k hs]

end

section
attribute [local simp] _root_.OSR.Toolkit.lp47ElementaryPole_intZ _root_.OSR.Toolkit.lp47ElementaryPole_intTh _root_.OSR.Toolkit.lp47ElementaryPole_intT _root_.OSR.Toolkit.lp47ElementaryPole_intS _root_.OSR.Toolkit.lp47ElementaryPole_intO _root_.OSR.Toolkit.lp47ElementaryPole_intM6 _root_.OSR.Toolkit.lp47ElementaryPole_intM4 _root_.OSR.Toolkit.lp47ElementaryPole_intM3 _root_.OSR.Toolkit.lp47ElementaryPole_intM2 _root_.OSR.Toolkit.lp47ElementaryPole_intM1 _root_.OSR.Toolkit.lp47ElementaryPole_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rule5_nondegenerate : CRule := {rule5 with
  id := rule5.id ++ "_nondegenerate"
  conditions := rule5.conditions ++ [.ne (.var "f") (.int 0),(.or (.ne (.var "m") (.int 0)) (.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)))),(.or (.ne (.var "m") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ge (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int 2)))))] }

theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rule5_nondegenerate,rule5,Defined,eval,Interp.real,hm] at H
  have em := (intValue?_eq _ _).1 hm
  have hprev : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have f := gs _ (show .ne (.var "f") (.int 0) ∈ rule5_nondegenerate.conditions by simp [rule5_nondegenerate,rule5])
  have g1 := gs _ (show (.or (.ne (.var "m") (.int 0)) (.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)))) ∈ rule5_nondegenerate.conditions by simp [rule5_nondegenerate,rule5])
  have g2 := gs _ (show (.or (.ne (.var "m") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ge (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int 2))))) ∈ rule5_nondegenerate.conditions by simp [rule5_nondegenerate,rule5])
  norm_num [Cond.Holds,Defined,eval,Interp.real,em] at f g1 g2
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) rule5.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m-1 < 0 → env "a"+env "b"*Fn.csc (env "e"+env "f"*v) ≠ 0) := by
    norm_num [rule5,Defined,eval,Interp.real,hm] at hv
    refine ⟨by tauto,by tauto,?_⟩
    intro hm1
    by_cases h : m<0
    · tauto
    have m0 : m=0 := by omega
    subst m
    norm_num at g1 g2
    by_contra! hz
    have si := Real.sin_sq_add_cos_sq (env "e"+env "f"*v)
    have sn : Real.sin (env "e"+env "f"*v) ≠ 0 := by tauto
    have cs : Real.cos (env "e"+env "f"*v) ≠ 0 := by tauto
    simp only [Fn.csc,one_div] at hz
    field_simp [sn] at hz
    have bEq : env "b" = -(env "a"*Real.sin (env "e"+env "f"*v)) := by linarith
    rcases g2 with hb | hba
    · rw [hb] at hz
      have ha : env "a" ≠ 0 := by tauto
      exact mul_ne_zero ha sn (by linarith)
    · have ha : env "a" ≠ 0 := by intro h; rw [h] at bEq; simp at bEq; tauto
      rw [bEq] at hba
      have hn := sq_pos_of_ne_zero (mul_ne_zero ha cs)
      rcases hba with hba | hba <;> nlinarith only [hba,hn,congrArg (fun x:ℝ => env "a" ^2*x) si]
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule5_nondegenerate,rule5,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have H := point v hv
    norm_num [rule5_nondegenerate,rule5,Defined,eval,Interp.real,recEnv,hm,hprev] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have H := point v hv
    norm_num [rule5_nondegenerate,rule5,Defined,eval,Interp.real,recEnv,hm,hprev] at hv ⊢
    grind
  · have slope := slopes _ (show rule5.integrals[0]! ∈ rule5_nondegenerate.integrals by simp [rule5_nondegenerate,rule5])
    norm_num [rule5_nondegenerate,rule5,Defined,eval,Interp.real,recEnv,hm,hprev] at slope ⊢
    have H := point t source.self_of_nhds
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD := (Real.hasDerivAt_tan H.2.1).comp t phase
    have binD := (OSR.Lp46Elementary.cscSlope phase (env "b") H.1).const_add (env "a")
    have powD := OSR.Lp41ShiftedPower.next_deriv binD (m-1) H.2.2
    rw [sub_add_cancel] at powD
    have D := (((tanD.mul powD).mul_const (env "f")⁻¹)).add (slope.const_mul (env "b"*env "m"))
    convert D using 1
    · funext y
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      rw [←em,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [Fn.csc,one_div]
      have sn := H.1
      have co := H.2.1
      have prev := OSR.Lp41ShiftedPower.next (env "a"+env "b"*(Real.sin (env "e"+env "f"*t))⁻¹) (m-1) (fun h => by simpa [Fn.csc,one_div] using H.2.2 h)
      rw [sub_add_cancel] at prev
      simp only [sub_eq_add_neg] at prev ⊢
      rw [prev]
      field_simp
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.lp47ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp47ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp47ElementaryWitnesses_intT _root_.OSR.Toolkit.lp47ElementaryWitnesses_intS _root_.OSR.Toolkit.lp47ElementaryWitnesses_intO _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intF _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintZ _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintTh _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintT _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintS _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintO _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM6 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM4 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM3 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM2 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM1 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule5_counterexample_real : ¬ rule5.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 0 else 1
  intro valid
  have gs : ∀ c ∈ rule5.conditions,c.Holds .real env := by norm_num [rule5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule5.body := by
    filter_upwards with y
    norm_num [rule5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  let H := rule5.integrals[0]!.2
  let k := eval .real (Function.update env "x" 0) H
  have slope : ∀ i ∈ rule5.integrals,HasDerivAt (fun v:ℝ => k*v) (eval .real (Function.update env "x" 0) i.2) 0 := by
    intro i hi
    simp only [rule5,List.mem_singleton] at hi
    subst i
    simpa [k,H,rule5] using (hasDerivAt_id' 0).const_mul k
  have bad := ((valid env gs 0 src).2 (fun _ x => k*x) slope).1.self_of_nhds
  norm_num [rule5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,recEnv] at bad

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp61Cx1.rubi4513r3_counterexample_complex). -/
theorem rule4_counterexample_complex : ¬ rule4.Holds .complex := by
  show ¬ AntiderivSubstHolds Interp.complex "x" rule4.conditions rule4.body rule4.result rule4.integrals rule4.substs
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivSubstHolds_result (fun s => if s = "a" then (-2 : ℂ) else if s = "e" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (-2 : ℂ) else if s = "e" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0) (1 : ℂ) rule4.body (by simp [rule4, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, S4_5.lp61Cx1_cx_sin_one, S4_5.lp61Cx1_cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, S4_5.lp61Cx1_cx_sin_2, S4_5.lp61Cx1_cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, S4_5.lp61Cx1_cx_sin_3, S4_5.lp61Cx1_cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, S4_5.lp61Cx1_cx_sin_4, S4_5.lp61Cx1_cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, S4_5.lp61Cx1_cx_sin_5, S4_5.lp61Cx1_cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, S4_5.lp61Cx1_cx_sin_6, S4_5.lp61Cx1_cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, S4_5.lp61Cx1_cx_sin_7, S4_5.lp61Cx1_cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, S4_5.lp61Cx1_cx_sin_8, S4_5.lp61Cx1_cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, S4_5.lp61Cx1_cx_sin_9, S4_5.lp61Cx1_cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, S4_5.lp61Cx1_cx_sin_10, S4_5.lp61Cx1_cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, S4_5.lp61Cx1_cx_sin_11, S4_5.lp61Cx1_cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, S4_5.lp61Cx1_cx_sin_12, S4_5.lp61Cx1_cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule4, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, S4_5.lp61Cx1_cx_sin_one, S4_5.lp61Cx1_cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, S4_5.lp61Cx1_cx_sin_2, S4_5.lp61Cx1_cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, S4_5.lp61Cx1_cx_sin_3, S4_5.lp61Cx1_cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, S4_5.lp61Cx1_cx_sin_4, S4_5.lp61Cx1_cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, S4_5.lp61Cx1_cx_sin_5, S4_5.lp61Cx1_cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, S4_5.lp61Cx1_cx_sin_6, S4_5.lp61Cx1_cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, S4_5.lp61Cx1_cx_sin_7, S4_5.lp61Cx1_cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, S4_5.lp61Cx1_cx_sin_8, S4_5.lp61Cx1_cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, S4_5.lp61Cx1_cx_sin_9, S4_5.lp61Cx1_cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, S4_5.lp61Cx1_cx_sin_10, S4_5.lp61Cx1_cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, S4_5.lp61Cx1_cx_sin_11, S4_5.lp61Cx1_cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, S4_5.lp61Cx1_cx_sin_12, S4_5.lp61Cx1_cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule4.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (-2 : ℂ) else if s = "e" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0) "x"
      (substAt Interp.complex (fun s => if s = "a" then (-2 : ℂ) else if s = "e" then (1 : ℂ) else if s = "p" then (1 : ℂ) else 0) rule4.substs "x" h (1 : ℂ))))).getD 0)) ?_ ?_
  · simp [rule4, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, S4_5.lp61Cx1_cx_sin_one, S4_5.lp61Cx1_cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, S4_5.lp61Cx1_cx_sin_2, S4_5.lp61Cx1_cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, S4_5.lp61Cx1_cx_sin_3, S4_5.lp61Cx1_cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, S4_5.lp61Cx1_cx_sin_4, S4_5.lp61Cx1_cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, S4_5.lp61Cx1_cx_sin_5, S4_5.lp61Cx1_cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, S4_5.lp61Cx1_cx_sin_6, S4_5.lp61Cx1_cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, S4_5.lp61Cx1_cx_sin_7, S4_5.lp61Cx1_cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, S4_5.lp61Cx1_cx_sin_8, S4_5.lp61Cx1_cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, S4_5.lp61Cx1_cx_sin_9, S4_5.lp61Cx1_cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, S4_5.lp61Cx1_cx_sin_10, S4_5.lp61Cx1_cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, S4_5.lp61Cx1_cx_sin_11, S4_5.lp61Cx1_cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, S4_5.lp61Cx1_cx_sin_12, S4_5.lp61Cx1_cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule4, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, substEnv, substAt, List.lookup] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, S4_5.lp61Cx1_cx_sin_one, S4_5.lp61Cx1_cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, S4_5.lp61Cx1_cx_sin_2, S4_5.lp61Cx1_cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, S4_5.lp61Cx1_cx_sin_3, S4_5.lp61Cx1_cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, S4_5.lp61Cx1_cx_sin_4, S4_5.lp61Cx1_cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, S4_5.lp61Cx1_cx_sin_5, S4_5.lp61Cx1_cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, S4_5.lp61Cx1_cx_sin_6, S4_5.lp61Cx1_cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, S4_5.lp61Cx1_cx_sin_7, S4_5.lp61Cx1_cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, S4_5.lp61Cx1_cx_sin_8, S4_5.lp61Cx1_cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, S4_5.lp61Cx1_cx_sin_9, S4_5.lp61Cx1_cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, S4_5.lp61Cx1_cx_sin_10, S4_5.lp61Cx1_cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, S4_5.lp61Cx1_cx_sin_11, S4_5.lp61Cx1_cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, S4_5.lp61Cx1_cx_sin_12, S4_5.lp61Cx1_cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = -2, e = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi4513r3_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule4_counterexample_real : ¬ rule4.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule4.conditions rule4.body rule4.result rule4.integrals rule4.substs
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
  refine not_antiderivSubstHolds_result (fun s => if s = "a" then (-2 : ℝ) else if s = "e" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule4, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule4, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule4.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (-2 : ℝ) else if s = "e" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) "x"
      (substAt Interp.real (fun s => if s = "a" then (-2 : ℝ) else if s = "e" then (1 : ℝ) else if s = "p" then (1 : ℝ) else 0) rule4.substs "x" h (1 : ℝ))))).getD 0)) ?_ ?_
  · simp [rule4, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule4, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, substEnv, substAt, List.lookup] at h

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.3 #6: rewriting as the same integral. -/
theorem rubi4513r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions
      rule7.body rule7.result
      rule7.integrals := by
  intro env _ t hF
  simp [rule7, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule7_fractional_real : rule7.HoldsF .real :=
  rubi4513r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule7_fractional_complex : rule7.HoldsF .complex :=
  rubi4513r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 4.5.1.3 #2 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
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
attribute [local simp] _root_.OSR.Rubi.S4_5_10.rule8
  _root_.OSR.Rubi.S4_5_1_2.rule50
  _root_.OSR.Rubi.S4_5_10.rule5
  _root_.OSR.Rubi.S4_5_10.rule7
  _root_.OSR.Rubi.S4_5_10.rule9_listRule9
  _root_.OSR.Rubi.S4_5_1_2.rule2
  _root_.OSR.Rubi.S4_5_1_2.rule23
  _root_.OSR.Rubi.S4_5_1_2.rule51_listRule50
  _root_.OSR.Rubi.S4_5_1_2.rule54
  _root_.OSR.Rubi.S4_5_1_4.rule3_listRule3
  _root_.OSR.Rubi.S4_5_10.rule6
  _root_.OSR.Rubi.S4_5_1_2.rule1
  _root_.OSR.Rubi.S4_5_1_2.rule53
  _root_.OSR.Rubi.S4_5_1_2.rule7
  _root_.OSR.Rubi.S4_5_11.rule17_x
  _root_.OSR.Rubi.S4_5_11.rule18
  _root_.OSR.Rubi.S4_5_1_2.rule26
  _root_.OSR.Rubi.S4_5_1_2.rule55
  _root_.OSR.Rubi.S4_5_1_2.rule56
  _root_.OSR.Rubi.S4_5_1_3.rule4
  _root_.OSR.Rubi.S4_5_1_1.rule10
  _root_.OSR.Rubi.S4_5_1_1.rule12
  _root_.OSR.Rubi.S4_5_1_1.rule17
  _root_.OSR.Rubi.S4_5_1_1.rule20
  _root_.OSR.Rubi.S4_5_1_3.rule5
  _root_.OSR.Rubi.S4_5_1_4.rule10
  _root_.OSR.Rubi.S4_5_1_2.rule36
  _root_.OSR.Rubi.S4_5_1_2.rule37
  _root_.OSR.Rubi.S4_5_1_2.rule75
  _root_.OSR.Rubi.S4_5_1_2.rule78
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem real_tandf (z : ℝ) (h : Interp.real.cos z ≠ 0) : Interp.real.tanDefined z := h

theorem complex_tandf (z : ℂ) (h : Interp.complex.cos z ≠ 0) : Interp.complex.tanDefined z
  := h

/-- 4.5.1.3 #2: rewriting as another integral. -/
theorem r4513c2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body
      rule2.result rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb2.mono fun x h => cscne _ h
  have e1 (a b z : 𝕜) (h : I.sin z ≠ 0) :
      a + b * I.fn .csc z = (b + a * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  refine ⟨⟨⟨hb1, (hb3.and hs).mono fun x h => K.int_defined _ k
      (left_ne_zero_of_mul (e1 _ _ _ h.2 ▸ K.ne_zero _ _ h.1))⟩, hs.mono fun x h => K.int_defined _
        k h,
    hs.mono fun x h => Or.inl (by rw [K.pow_int]; exact zpow_ne_zero k h)⟩, fun Φ h1 => ?_⟩
  refine h1.congr_deriv ?_
  rw [e1 _ _ _ hs.self_of_nhds]
  simp only [K.pow_int, mul_zpow, inv_zpow]
  ring

theorem rule2_fractional_real : rule2.HoldsF .real :=
  r4513c2_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.section4_5_1_real_tri S4_5.real_csc

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  r4513c2_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.section4_5_1_complex_tri S4_5.complex_csc

/-- 4.5.1.3 #3: rewriting as another integral. -/
theorem rubi4513r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (opn : ∀ c d t,
      (I.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, I.tanDefined (c + d * x)) ∧
        ContinuousAt (fun x => I.tan (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .sec (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .sec (c + d * x)) t) ∧
      (I.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .csc (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .cot (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .cot (c + d * x)) t)) :
    AntiderivSubstHoldsF I P "x" rule4_nondegenerate.conditions
      rule4_nondegenerate.body
      rule4_nondegenerate.result rule4_nondegenerate.integrals
        rule4_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule4_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, hf⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (e + f * x)) p := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .csc (e + f * x)) m := by tauto
  have e1 : p = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    rw [← hk]
    field_simp
    ring
  have e2 : p + 1 = ((2 * k + 2 : ℤ) : 𝕜) := by rw [e1]; push_cast; ring
  have hc0 := K.ne_zero _ _ hb1.self_of_nhds
  have hs0 := cscne _ hb2.self_of_nhds
  have hu0 : I.fn .csc (e + f * t) ≠ 0 := by rw [tri.2.2.1]; exact inv_ne_zero hs0
  have e3 : (-1 + I.fn .csc (e + f * t)) * (1 + I.fn .csc (e + f * t)) =
      (I.cos (e + f * t) * (I.sin (e + f * t))⁻¹) ^ 2 := by
    rw [← cot]
    linear_combination cscr _ hb2.self_of_nhds
  have h0 : (-1 + I.fn .csc (e + f * t)) * (1 + I.fn .csc (e + f * t)) ≠ 0 := by
    rw [e3]
    exact pow_ne_zero 2 (mul_ne_zero hc0 (inv_ne_zero hs0))
  have hc1 : ContinuousAt (fun x : 𝕜 => -1 + x) (I.fn .csc (e + f * t)) := by fun_prop
  have hc2 : ContinuousAt (fun x : 𝕜 => 1 + x) (I.fn .csc (e + f * t)) := by fun_prop
  rw [hk, e2, e1]
  refine ⟨⟨hb2, ⟨⟨(hc1.eventually_ne (left_ne_zero_of_mul h0)).mono fun x h => K.int_defined _ _ h,
    (hc2.eventually_ne (right_ne_zero_of_mul h0)).mono fun x h => K.int_defined _ _ h⟩,
    K.defined_affine_nhds hb3.self_of_nhds⟩, K.int_defined_nhds hu0 _,
    (continuousAt_id.eventually_ne hu0).mono fun x h => Or.inl (by
      rw [K.pow_int]; exact zpow_ne_zero _ h)⟩, fun Φ h1 => ⟨Or.inl hf, ?_⟩⟩
  refine ((h1.comp t (cscd e f t hb2.self_of_nhds).1).const_mul _).neg.congr_deriv ?_
  simp only [K.pow_int]
  rw [← mul_zpow, e3, cot, tri.2.2.1]
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W
  generalize I.sin (e + f * t) = s at *
  generalize I.cos (e + f * t) = c at *
  simp only [mul_pow, mul_zpow, inv_pow, inv_zpow, zpow_add₀ hs0, zpow_add₀ hc0, zpow_mul, zpow_one]
  norm_cast
  have h3 := zpow_ne_zero k (pow_ne_zero 2 hs0)
  field_simp

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real :=
  rubi4513r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_5.section4_5_1_real_cotd S4_5.section4_5_1_real_cscr Toolkit.section4_5_1_real_cscd
    Toolkit.section4_5_1_real_tri S4_5.real_csc Toolkit.section4_5_1_real_cot Toolkit.section4_5_1_real_trig S4_5.real_opn

theorem rule4_nondegenerate_fractional_complex : rule4_nondegenerate.HoldsF .complex :=
  rubi4513r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_5.section4_5_1_complex_cotd
    S4_5.section4_5_1_complex_cscr Toolkit.section4_5_1_complex_cscd Toolkit.section4_5_1_complex_tri S4_5.complex_csc Toolkit.section4_5_1_complex_cot Toolkit.section4_5_1_complex_trig S4_5.complex_opn

omit [CharZero 𝕜] in
/-- 4.5.1.3 #5: lowering `m` by 1. -/
theorem r4513c5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tandf : ∀ z, I.cos z ≠ 0 → I.tanDefined z) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body
      rule5_nondegenerate.result rule5_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hf, -, -⟩ := hcs
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb4 : ∀ᶠ x in 𝓝 t, I.tanDefined (e + f * x) := hb3.mono fun x h =>
    tandf _ (ne_zero_pow two_ne_zero (K.ne_of_closed_neg_one h))
  have hb5 := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h20 := K.ne_zero _ _ hb2.self_of_nhds
  have hc0 := tri.2.2.2.2 _ hb4.self_of_nhds
  have hs0 := cscne _ hb1.self_of_nhds
  refine ((((tand e f t hb4.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn .csc (e + f * v)) hb2.self_of_nhds
      (((cscd e f t hb1.self_of_nhds).1.const_mul _).const_add _))).mul_const _).add
        (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  have h5 : (I.cos (e + f * t) ^ 2)⁻¹ = 1 + I.tan (e + f * t) ^ 2 := by
    rw [tri.1]
    field_simp
    linear_combination -trig.2.2 (e + f * t)
  have h6 : I.fn .cot (e + f * t) = (I.tan (e + f * t))⁻¹ := by
    rw [cot, tri.1, mul_inv, inv_inv, mul_comm]
  have h7 : I.tan (e + f * t) ≠ 0 := by
    rw [tri.1]
    exact mul_ne_zero hs0 (inv_ne_zero hc0)
  rw [h5, h6, K.pow_add_neg_one _ h20]
  generalize P.pow (a + b * I.fn .csc (e + f * t)) m = W
  field_simp
  ring

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  r4513c5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.section4_5_1_real_tand S4_5.section4_5_1_real_cotd S4_5.section4_5_1_real_cscr
    Toolkit.section4_5_1_real_cscd Toolkit.section4_5_1_real_tri Toolkit.section4_5_1_real_cot S4_5.real_csc Toolkit.section4_5_1_real_trig real_tandf

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  r4513c5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.section4_5_1_complex_tand S4_5.section4_5_1_complex_cotd
    S4_5.section4_5_1_complex_cscr Toolkit.section4_5_1_complex_cscd Toolkit.section4_5_1_complex_tri Toolkit.section4_5_1_complex_cot S4_5.complex_csc Toolkit.section4_5_1_complex_trig complex_tandf

end

end OSR.Rubi.S4_5_1_3
