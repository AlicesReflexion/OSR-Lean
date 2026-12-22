module

public import OSR.Toolkit.WeakerConditions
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
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Secant
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSRTest.Calculus
public import OSR.Toolkit.MonomialCarry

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rule5_nondegenerate : CRule := {rule5 with
  id := rule5.id ++ "_nondegenerate"
  conditions := [] ++ [.ne (.var "f") (.int 0),(.or (.ne (.var "m") (.int 0)) (.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)))),(.or (.ne (.var "m") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ge (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int 2)))))] }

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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
  r4513c2_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  r4513c2_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined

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
  rubi4513r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear
    Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined Toolkit.real_cot_eq Toolkit.real_trig_derivatives Toolkit.real_trig_domains_open

theorem rule4_nondegenerate_fractional_complex : rule4_nondegenerate.HoldsF .complex :=
  rubi4513r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_cot_eq Toolkit.complex_trig_derivatives Toolkit.complex_trig_domains_open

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
  r4513c5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.hasDerivAt_real_interp_tan_linear Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq
    Toolkit.hasDerivAt_real_csc_linear Toolkit.real_trig_quotients Toolkit.real_cot_eq Toolkit.real_sin_ne_zero_of_csc_defined Toolkit.real_trig_derivatives real_tandf

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  r4513c5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.hasDerivAt_complex_interp_tan_linear Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear Toolkit.complex_trig_quotients Toolkit.complex_cot_eq Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_trig_derivatives complex_tandf

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule3_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule3.x rule3.conditions rule3.body rule3.result
      rule3.integrals rule3.substs :=
  antiderivSubstHoldsF_pair (by decide) (.csc A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have he : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by simpa [evalF, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    obtain ⟨jp, hp⟩ := odd_param K (m := "p") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0b : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have h0p : env "p" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int (-1)) (.inv K (.mul (.var (m := "f") (by decide) (by
      decide)) (.pow_int (z := 2 * jp) K (.var (m := "b") (by decide) (by decide)) h0b (.add (.var (m
      := "p") (by decide) (by decide)) (.mul (.int (-1)) (.int 1))) (by
          rw [hp]
          push_cast
          ring)))
      (mul_ne_zero h0f (zpow_ne_zero _ h0b))))
    refine ⟨_, _, _, _, fr.line_self _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_pow K (o₂ := .cos) (fun _ _ => rfl) "p" (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_of_csc A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * (I.fn .csc) u) ≠ 0 := (congrArg (fun w => env "a" + env "b" *
      (I.fn .csc) w) hφ0) ▸ K.base_ne (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨hsin, (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), (env "a" + env "b" * (I.fn
      .csc) u), (env "b"), (I.fn .csc) u, hr0, h0b, (A.csc_eq u ▸ inv_ne_zero hsin), rfl, fun N ha hb
      hc' ht hφ => ⟨0, -2 * jp, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jp : ℤ) = ((env "b") ^ (2 * jp : ℤ))⁻¹ * (env "b") ^ (0 : ℤ) from
      (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0b]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.spot_of v (1 * (I.fn .csc) u) ((I.fn .csc) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .csc) u) "x" = (I.fn .csc) u :=
      (Function.update_self ..).trans (one_mul _)
    have hT : evalF I P (Function.update env "x" v) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = (I.fn .csc) u := congrArg ((I.fn .csc)) hφ
    have fx : Function.update env "x" (1 * (I.fn .csc) u) "x" = N.mon 0 0 0 1 :=
      (Function.update_self ..).trans (by simp [Bases.mon, ha, hb, ht])
    have hq := (TrigPair.csc (P := P) A).square u hsin
    rw [← hc'] at hq
    have g1 : ((((-1 : ℤ) : 𝕜) * env "a") + (env "b" * (1 * (I.fn .csc) u))) = N.mon (-1) 2 2 0 :=
      N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination -he)
      hq
    have g2 : (env "a" + (env "b" * (I.fn .csc) u)) = N.mon 1 0 0 0 := N.mon_self ha
    have vg2 : evalF I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * (I.fn .csc) w))) hφ).trans g2
    have vcos : evalF I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 (-1) := (congrArg I.cos hφ).trans (by
          rw [A.cos_cot _ hsin]
          simp [Bases.mon, hc', ht, A.csc_eq, mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "p") K vcos hp (.shift (m := "m") (z := jp) K
      (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.to_var (hT.trans hy.symm)))) vg2
      ⟨trivial, ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ((Fixed.inv K (.int 2) (by norm_num)) _ (.update (x
      := "x") (N := "I1") _)).1⟩⟩ (show (env "m" + ((env "p" + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) *
      P.pow (((2 : ℤ) : 𝕜)) ((-1 : ℤ) : 𝕜))) = env "m" + ((jp : ℤ) : 𝕜) from (by
          rw [hp]
          push_cast
          rw [K.pow_neg_one]
          ring))))
      (.pow K ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, g1⟩ (.half K (.add (S.int_var (m := "p") hp
      (by decide)) (.mul (.lit (-1)) (.lit 1))) (jp) (by ring)))) (.pow K (.pow K (.var fx) (.add
      (S.int_var (m := "p") hp (by decide)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring)
      (by ring)

theorem rule3_fractional_real : CRule.HoldsF rule3 .real :=
  rule3_substF PowerCalc.real FunCalc.real

theorem rule3_fractional_complex : CRule.HoldsF rule3 .complex :=
  rule3_substF PowerCalc.complex FunCalc.complex

end

end OSR.Rubi.S4_5_1_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_5_1_3.rule5_fractional_complex : OSR.Rubi.S4_5_1_3.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_3.rule5_nondegenerate) rfl [(.or (.ne (.var "m") (.int 0)) (.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)))), (.or (.ne (.var "m") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ge (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int 2)))))]
    (by simp [OSR.Rubi.S4_5_1_3.rule5, OSR.Rubi.S4_5_1_3.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_5_1_3.rule5])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_5_1_3.rule5])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_3.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_5_1_3.rule5_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_3.rule5_fractional_real : OSR.Rubi.S4_5_1_3.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_3.rule5_nondegenerate) rfl [(.or (.ne (.var "m") (.int 0)) (.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)))), (.or (.ne (.var "m") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ge (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int 2)))))]
    (by simp [OSR.Rubi.S4_5_1_3.rule5, OSR.Rubi.S4_5_1_3.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_5_1_3.rule5])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_5_1_3.rule5])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_3.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_3.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_3.rule5_real : OSR.Rubi.S4_5_1_3.rule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_3.rule5_nondegenerate) rfl [(.or (.ne (.var "m") (.int 0)) (.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)))), (.or (.ne (.var "m") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ge (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int 2)))))]
    (by simp [OSR.Rubi.S4_5_1_3.rule5, OSR.Rubi.S4_5_1_3.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_5_1_3.rule5])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_5_1_3.rule5])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_3.rule5])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_3.rule5_nondegenerate_real

theorem OSR.Rubi.S4_5_1_3.rule4_fractional_complex : OSR.Rubi.S4_5_1_3.rule4.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_3.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_3.rule4, OSR.Rubi.S4_5_1_3.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_3.rule4_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_3.rule4_fractional_real : OSR.Rubi.S4_5_1_3.rule4.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_3.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_3.rule4, OSR.Rubi.S4_5_1_3.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_3.rule4_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_3.rule4_real : OSR.Rubi.S4_5_1_3.rule4.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_3.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_3.rule4, OSR.Rubi.S4_5_1_3.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_3.rule4_nondegenerate_real
