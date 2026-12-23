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
public import OSR.RecLin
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
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialCarry
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.Secant
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_1_4

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule16_real : rule16.Holds .real := by
  apply Toolkit.replace_one_residual
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "c" + env "d" * env "x")
  have hn : Real.sin (env "c" + env "d" * env "x") ≠ 0 := by
    norm_num [rule16, Defined, eval, Interp.real] at h
    tauto
  have ex : (Real.cot (env "c" + env "d" * env "x")) ^ 2 = -1 + ((Real.sin (env "c" + env "d" * env "x"))⁻¹)^2 := by
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hn]
    linear_combination circle
  norm_num [rule16, Defined, eval, Interp.real, Fn.csc, hn, ex] at h ⊢
  exact h

theorem rule6_real : rule6.Holds .real := by
  apply Toolkit.holds_of_two_constant_residuals rule6.body (rule6.integrals[0]!).2 (rule6.integrals[1]!).2 (S4.lp40ElementaryProofs_coeff1 rule6.result) (S4.lp40ElementaryProofs_coeff2 rule6.result) (by decide) (by decide)
  intro env guards t h
  norm_num [rule6, S4.lp40ElementaryProofs_coeff1, S4.lp40ElementaryProofs_coeff2, Toolkit.lp40ElementaryProofs_leftFactor, Defined, eval, Interp.real] at h ⊢
  obtain ⟨⟨hs,hi⟩,_⟩ := h
  and_intros <;> first | exact hs | exact hi | ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem conjugate_prod (a b z : ℝ) (ab : a^2=b^2) (hs : Real.sin z≠0) :
    (a+b*(Real.sin z)⁻¹)*(-a+b*(Real.sin z)⁻¹)=a^2*(Real.cot z)^2 := by
  rw [Real.cot_eq_cos_div_sin]
  field_simp
  linear_combination -ab - a^2 * (Real.sin_sq_add_cos_sq z)

theorem nonzero_power_identity (a e q u v : ℝ) (m n : ℤ)
    (he:e≠0) (hq:q≠0) (hv:v≠0) (h:u*v=a^2*q^2) :
    (a^(2*n)*e^(-2*n))*((e*q)^(m+2*n)*(v^n)⁻¹)=(e*q)^m*u^n := by
  have hn : v^n≠0 := zpow_ne_zero _ hv
  have hz : e*q≠0 := mul_ne_zero he hq
  have eq := congrArg (fun t:ℝ => t^n) h
  simp only [mul_zpow] at eq
  rw [zpow_add₀ hz,mul_zpow e q]
  rw [show -2*n=-(2*n) by ring,zpow_neg]
  simp only [zpow_mul, zpow_ofNat] at *
  field_simp
  simp only [mul_zpow]
  linear_combination (e^2)^n*eq.symm

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rule10_nondegenerate : CRule := { rule10 with id := rule10.id ++ "_nondegenerate",conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.var "n")), (.gt (.int 0) (.var "n"))] ++ [(.or (.gt (.int 0) (.var "m")) (.eq (.var "d") (.int 0))), (.or (.gt (.int 0) (.var "m")) (.ne (.app1 .cos (.var "c")) (.int 0))), (.or (.gt (.int 0) (.var "m")) (.or (.ne (.var "e") (.int 0)) (.ge (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n"))) (.int 0))))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 850000 in
theorem rule10_nondegenerate_real : rule10_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rule10_nondegenerate,rule10,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rule10_nondegenerate,rule10,Defined,eval,Interp.real,hn] at H
  have em := (intValue?_eq _ _).1 hm
  have en := (intValue?_eq _ _).1 hn
  have i2 : intValue? (2*env "n")=some (2*n) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have im2 : intValue? (-(2*env "n"))=some (-(2*n)) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have is : intValue? (env "m"+2*env "n")=some (m+2*n) := (intValue?_eq _ _).2 (by rw [em,en];push_cast;ring)
  have h := gs _ (show rule10.conditions[0]! ∈ rule10_nondegenerate.conditions by simp [rule10,rule10_nondegenerate])
  have hneg := gs _ (show rule10.conditions[2]! ∈ rule10_nondegenerate.conditions by simp [rule10,rule10_nondegenerate])
  norm_num [rule10,rule10_nondegenerate,Cond.Holds,Defined,eval,Interp.real] at h hneg
  have ab : env "a"^2=env "b"^2 := by linarith
  have nn : n<0 := by rw [en] at hneg;exact_mod_cast hneg
  have g0 := gs _ (show (.or (.gt (.int 0) (.var "m")) (.eq (.var "d") (.int 0))) ∈ rule10_nondegenerate.conditions by simp [rule10,rule10_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g0
  have g1 := gs _ (show (.or (.gt (.int 0) (.var "m")) (.ne (.app1 .cos (.var "c")) (.int 0))) ∈ rule10_nondegenerate.conditions by simp [rule10,rule10_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g1
  have g2 := gs _ (show (.or (.gt (.int 0) (.var "m")) (.or (.ne (.var "e") (.int 0)) (.ge (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n"))) (.int 0)))) ∈ rule10_nondegenerate.conditions by simp [rule10,rule10_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at g2

  have g0' : m<0 ∨ env "d"=0 := by rw [em] at g0;exact_mod_cast g0
  have g1' : m<0 ∨ Real.cos (env "c")≠0 := by rw [em] at g1;exact_mod_cast g1
  let Z (z:ℝ) := env "c"+env "d"*z
  let Q (z:ℝ) := Real.cot (Z z)
  let U (z:ℝ) := env "a"+env "b"*(Real.sin (Z z))⁻¹
  let V (z:ℝ) := -(env "a")+env "b"*(Real.sin (Z z))⁻¹
  have pc (z:ℝ) (hs:Defined Interp.real (Function.update env "x" z) rule10.body) :
      env "a"≠0 ∧ Real.sin (Z z)≠0 ∧ U z≠0 ∧ Q z≠0 ∧ V z≠0 ∧ (m+2*n<0 → env "e"≠0) := by
    norm_num [rule10,Defined,eval,Interp.real,hn,hm,nn,Fn.csc] at hs
    have sn : Real.sin (Z z)≠0 := by dsimp [Z];tauto
    have plus : U z≠0 := by simpa [U,Z] using (show env "a"+env "b"*(Real.sin (Z z))⁻¹≠0 by dsimp [Z];tauto)
    have ha : env "a"≠0 := by
      intro za
      rw [za] at ab
      have zb : env "b"=0 := by simpa using ab.symm
      simp [U,za,zb] at plus
    have q : Q z≠0 := by
      by_cases mm : m<0
      · dsimp [Q,Z];grind
      · have d := g0'.resolve_left mm
        have hc := g1'.resolve_left mm
        have hcos : Real.cos (Z z)≠0 := by simpa [Z,d] using hc
        simpa [Q,Real.cot_eq_cos_div_sin] using div_ne_zero hcos sn
    have prod := conjugate_prod _ _ (Z z) ab sn
    have vv : V z≠0 := by
      intro zero
      change U z*V z=env "a"^2*(Q z)^2 at prod
      simp [zero,ha,q] at prod
    refine ⟨ha,sn,plus,q,vv,?_⟩
    intro k ze
    by_cases mm : m<0
    · simp [mm,ze] at hs
    · have hm0 : ¬env "m"<0 := by rw [em];exact_mod_cast mm
      have h := (g2.resolve_left hm0).resolve_left (by simpa using ze)
      rw [em,en] at h
      have hc : (0:ℝ) ≤ (m:ℝ)+2*(n:ℝ) := by rcases h with h | h <;> linarith
      exact (not_le_of_gt k) (by exact_mod_cast hc)
  have p := pc t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule10_nondegenerate,rule10,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    obtain ⟨ha,sn,u,q,v,e⟩ := pc z hz
    dsimp [U,V,Q,Z] at *
    norm_num [rule10_nondegenerate,rule10,Defined,eval,Interp.real,hm,hn,i2,im2,is,nn,sn,Fn.csc,v,zpow_ne_zero n v,q]
    exact e
  · filter_upwards with z
    norm_num [rule10_nondegenerate,rule10,Defined,eval,recEnv,Interp.real,hn,i2,im2,p.1]
    omega
  · have d := slopes _ (show rule10.integrals[0]! ∈ rule10_nondegenerate.integrals by simp [rule10,rule10_nondegenerate])
    norm_num [rule10_nondegenerate,rule10,eval,Interp.real,recEnv,hm,hn,i2,im2,is,Fn.csc] at d ⊢
    rw [←zpow_neg]
    apply (d.const_mul ((env "a")^(2*n)*(env "e")^(-(2*n)))).congr_deriv
    change _ = (env "e"*Q t)^m*(U t)^n
    by_cases e : env "e"≠0
    · simpa only [neg_mul] using nonzero_power_identity _ _ _ _ _ m n e p.2.2.2.1 p.2.2.2.2.1 (conjugate_prod _ _ (Z t) ab p.2.1)
    · have e0 := not_ne_iff.mp e
      have mm : m ≠ 0 := by grind
      rw [e0]
      simp [zero_zpow _ mm,zero_zpow _ (show (2*n)≠0 by omega)]

theorem r4514c10Nondeg_real_applies : ∃ env t, Toolkit.lp50ElementaryApplicability_AdmitsNonzero Interp.real rule10_nondegenerate env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "m" then -1 else if s = "n" then -1 else 1
  have sq : (0:ℝ)<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have sp : (0:ℝ)<1+Real.sqrt 2 := by positivity
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rule10_nondegenerate,rule10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,ne_of_gt sq,ne_of_gt sp]
  · filter_upwards with z
    norm_num [rule10_nondegenerate,rule10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,ne_of_gt sq,ne_of_gt sp]
  · norm_num [rule10_nondegenerate,rule10,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,ne_of_gt sq,ne_of_gt sp]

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_1_4_r12 with non-degeneracy conditions (numerically checked) -/
def rule12_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_4_r12_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 13504
  description := "RUBI 4.5.1.4 #12"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:12" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#12"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule12_nondegenerate_real : rule12_nondegenerate.Holds .real := by
  refine antiderivRec_lin2_def rule12_nondegenerate.body (rule12_nondegenerate.integrals[0]!).2 (rule12_nondegenerate.integrals[1]!).2 (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have guard0 := hcs (rule12_nondegenerate.conditions[0]!) (by simp [rule12_nondegenerate])
  norm_num [rule12_nondegenerate, Cond.Holds, Defined, eval, Interp.real, i2, im] at guard0
  have guard1 := hcs (rule12_nondegenerate.conditions[1]!) (by simp [rule12_nondegenerate])
  norm_num [rule12_nondegenerate, Cond.Holds, Defined, eval, Interp.real, i2, im] at guard1

  have h0 := hF.self_of_nhds
  norm_num [rule12_nondegenerate, Defined, eval, Interp.real, i2, im] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [Defined, eval, Interp.real, im]; assumption
  · norm_num [Defined, eval, Interp.real, im]; assumption
  · filter_upwards [hF] with w hw
    norm_num [rule12_nondegenerate, Defined, eval, Interp.real, i2, im] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    norm_num [rule12_nondegenerate, Defined, eval, Interp.real, Fn.csc, one_div, i2, im] at hw ⊢
    repeat' casesm* _ ∧ _
    refine ⟨⟨by assumption,by assumption⟩,?_⟩
    have hs : Real.sin (env "c" + env "d"*w) ≠ 0 := by assumption
    have hd : env "a"+env "b"*(Real.sin (env "c"+env "d"*w))⁻¹ ≠ 0 := by assumption
    convert mul_ne_zero hd hs using 1
    field_simp
    ring
  · norm_num [rule12_nondegenerate, eval, Interp.real, Fn.csc, i2, im]
    have hs : Real.sin (env "c"+env "d"*t) ≠ 0 := by assumption
    have hd : env "a"+env "b"*Fn.csc (env "c"+env "d"*t) ≠ 0 := by assumption
    let S := Real.sin (env "c"+env "d"*t)
    change env "a"+env "b"*(1/S) ≠ 0 at hd
    have hrewrite : env "b"+env "a"*S=(env "a"+env "b"*(1/S))*S := by dsimp [S]; field_simp; ring
    have hu : env "b"+env "a"*S ≠ 0 := hrewrite ▸ mul_ne_zero hd hs
    generalize Real.sqrt (env "e"*Real.cot (env "c"+env "d"*t))=W
    simp only [show Real.sin (env "c"+env "d"*t) = S from rfl]
    have hh : S ≠ 0 := hs
    have hu' : env "a"*S+env "b" ≠ 0 := by rwa [add_comm]
    simp only [one_div] at hd
    field_simp [*]
    ring

end

section
attribute [local simp] _root_.OSR.Toolkit.real_sin_one_pos _root_.OSR.Toolkit.sqrt_sin_one_ne _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.real_cos_one_pos _root_.OSR.Toolkit.sqrt_cot_ne
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.real_sin_one_pos,_root_.OSR.Toolkit.real_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule20_source_real : rule20_source.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand Interp.real
  intro env guards w hw
  have gm := guards _ (show rule20_source.conditions[2]! ∈ rule20_source.conditions by simp [rule20_source])
  have gn := guards _ (show rule20_source.conditions[1]! ∈ rule20_source.conditions by simp [rule20_source])
  normalise [rule20_source,Cond.Holds, Defined, eval, Interp.real] at gm gn
  obtain ⟨i,hi⟩ := gm
  obtain ⟨j,hj⟩ := gn
  have hsum : intValue? (env "m"+env "n" : ℝ) = some (i+j) := (intValue?_eq _ _).mpr (by rw [(intValue?_eq _ _).mp hi,(intValue?_eq _ _).mp hj]; push_cast; rfl)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  normalise [rule20_source,Defined,eval,Interp.real,Fn.csc,Real.cot_eq_cos_div_sin,hi,hj,hsum,im] at hw ⊢
  have hs : Real.sin (env "c"+env "d"*w) ≠ 0 := by tauto
  have snz := mul_ne_zero (zpow_ne_zero i hs) (zpow_ne_zero j hs)
  have factor (a b : ℝ) := Toolkit.sourceCosecant_split a b _ hs
  simp only [factor, div_ne_zero_iff,div_zpow,zpow_add₀ hs] at hw ⊢
  constructor
  · tauto
  · ring

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule5_source_real : rule5_source.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand Interp.real
  intro env guards w hw
  have i1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)
  normalise [rule5_source, Defined, eval, Interp.real, i1, i2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  simpa only [inv_div] using Toolkit.cancel_cotangent_quotient (env "a") (env "b") _ _ hw.1 (div_ne_zero hw.2.1 hw.2.2)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_1_4_r3 with non-degeneracy conditions (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_4_r3_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "m") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 13503
  description := "RUBI 4.5.1.4 #3"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:3" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#3"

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

set_option maxHeartbeats 1000000 in
theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
    rule3_nondegenerate.result rule3_nondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [rule3_nondegenerate])
  have hn1_0 : env "d" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc1
  have hn1_1 : env "m" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc1
  have hn1_2 : env "m" + (-1) ≠ 0 := by
    have h := hc1
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkm, Real.cot_eq_cos_div_sin] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rule3_nondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule3_nondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧
          (m < 0 →
          (env "e" *
          (Real.cos ((env "c" + (env "d" * w))) / Real.sin ((env "c" + (env "d" * w))))) ≠ 0) := by
    intro w h
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkm, Real.cot_eq_cos_div_sin] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, emmm2, Real.cot_eq_cos_div_sin] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule3_nondegenerate, Defined, eval, recEnv, Interp.real, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        Real.cot_eq_cos_div_sin] at h hn1_0 hn1_1 hn1_2 ⊢
    try tauto
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "e" *
        (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m - 2) *
        ((env "a" * env "m") +
        ((env "b" * (env "m" + (-1))) * (Real.sin ((env "c" + (env "d" * t))))⁻¹))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, emmm2, Fn.csc, Real.cot_eq_cos_div_sin, sub_eq_add_neg,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule3_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule3_nondegenerate.result) =
            fun w => (((((-1) * env "e") *
            ((env "e" *
            (Real.cos ((env "c" + (env "d" * w))) / Real.sin ((env "c" + (env "d" * w)))))) ^ (m -
            1)) * ((env "a" * env "m") +
            ((env "b" * (env "m" + (-1))) * (Real.sin ((env "c" + (env "d" * w))))⁻¹))) *
            (((env "d" * env "m") * (env "m" + (-1))))⁻¹) +
            (((-1) * (env "e") ^ 2) * (env "m")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule3_nondegenerate, eval, recEnv, Interp.real, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Fn.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule3_nondegenerate.body =
        ((env "e" *
        (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m) *
        (env "a" + (env "b" * (Real.sin ((env "c" + (env "d" * t))))⁻¹)) := by
      simp [rule3_nondegenerate, eval, Interp.real, hkm, Fn.csc, Real.cot_eq_cos_div_sin]
    rw [hfun, hEF]
    obtain ⟨hs0, hBm0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "e" *
        (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" +
        (env "d" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) * env "e"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "e")).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))) hs0)))).mul ((hasDerivAt_const t ((env "a" * env "m"))).add ((hasDerivAt_const t ((env "b" * (env "m" + (-1))))).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))).inv hs0)))).mul (hasDerivAt_const t ((((env "d" * env "m") * (env "m" + (-1))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      show m - 1 - 1 = m -
          2 by ring]
    have hn1_1c : ((m : ℤ) : ℝ) ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn1_1
    have hn1_2c : ((m : ℤ) : ℝ) + (-1) ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn1_2
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd (by norm_num) hn1_1c
    · have hdmm : (env "e" *
        (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" +
        (env "d" * t))))) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m -
          1) = ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m -
          2) * ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "e" *
            (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) (m -
            2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m) =
          ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m -
          2) * ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "e" *
            (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) (m -
            2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m +
          1) = ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m -
          2) * ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "e" *
            (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) (m -
            2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m +
          2) = ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m -
          2) * ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ 4 := by
        have := Toolkit.zpow_add_natCast_of ((env "e" *
            (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) (m -
            2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "e" *
          (Real.cos ((env "c" + (env "d" * t))) / Real.sin ((env "c" + (env "d" * t)))))) ^ (m -
          2) = Pm
      generalize Real.sin (env "c" + env "d" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
      field_simp
      ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus

/-- `rubi4514r13` with the condition `b ≠ 0`. -/
def rule13_nondegenerate : CRule :=
  { rule13 with
    id := rule13.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int 0)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.4 #13: splitting into two integrals. -/
theorem rubi4514r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions
      rule13_nondegenerate.body
        rule13_nondegenerate.result
      rule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_nondegenerate, rule13, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.cot_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn Op1.cot (c + d * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.fn Op1.cot (c + d * t)) (m + (-2)) = P.pow (e * I.fn Op1.cot (c + d * t))
    m / (e * I.fn Op1.cot (c + d * t)) ^ 2 := by
    rw [K.pow_shift hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 h2 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + (-2)) = W1 at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) m = W2 at *
  have hsc2 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF
  .real :=
  rubi4514r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF
  .complex :=
  rubi4514r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.4 #8: rewriting as the same integral. -/
theorem rubi4514r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions
      rule8.body rule8.result
      rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule8_fractional_real : rule8.HoldsF .real :=
  rubi4514r8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule8_fractional_complex : rule8.HoldsF .complex :=
  rubi4514r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 4.5.1.4 #15: splitting into two integrals. -/
theorem rubi4514r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.cot_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn Op1.cot (c + d * x)) (m + 2) :=
    hbb.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.fn Op1.cot (c + d * t)) (m + 2) = P.pow (e * I.fn Op1.cot (c + d * t)) m
    * (e * I.fn Op1.cot (c + d * t)) ^ 2 :=
    K.pow_shift hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 h2 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 2) = W1 at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) m = W2 at *
  have hsc2 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi4514r15_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi4514r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.1.4 #19: rewriting as the same integral. -/
theorem rubi4514r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      rule19.body rule19.result
      rule19.integrals := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule19_fractional_real : rule19.HoldsF .real :=
  rubi4514r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rubi4514r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.1.4 #21: rewriting as the same integral. -/
theorem rubi4514r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions
      rule21.body rule21.result
      rule21.integrals := by
  intro env _ t hF
  simp [rule21, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule21_fractional_real : rule21.HoldsF .real :=
  rubi4514r21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule21_fractional_complex : rule21.HoldsF .complex :=
  rubi4514r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem section4StatedTrigRewrites_cot_r (u : ℝ) : Interp.real.fn .cot u = Real.cot u := rfl

theorem section4StatedTrigRewrites_csc_r (u : ℝ) : Interp.real.fn .csc u = 1 / Real.sin u := rfl

theorem section4StatedTrigRewrites_cotDef_r (u : ℝ) : Interp.real.fnDefined .cot u ↔ Real.sin u ≠ 0 := Iff.rfl

theorem cscDef_r (u : ℝ) : Interp.real.fnDefined .csc u ↔ Real.sin u ≠ 0 := Iff.rfl

/-- 4.5.1.4 #17: `cot^m = (csc² - 1)^(m/2)` for `m/2` a positive integer. -/
theorem rule17_fractional_real : rule17.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule17.conditions
    rule17.body rule17.result
      rule17.integrals
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, section4StatedTrigRewrites_cot_r,
    section4StatedTrigRewrites_csc_r, section4StatedTrigRewrites_cotDef_r, cscDef_r] at *
  obtain ⟨-, ⟨k, hk⟩, -, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk
  obtain rfl : m = 2 * (k : ℝ) := by linarith
  obtain ⟨⟨hT, hCt⟩, hS, hA⟩ := hF
  have e : ∀ x, Real.sin x ≠ 0 → -1 + (1 / Real.sin x) ^ 2 = Real.cot x ^ 2 := fun x hx => by
    rw [Real.cot_eq_cos_div_sin, div_pow, div_pow, Real.cos_sq' x]
    field_simp
    ring
  have hG : ∀ᶠ x in 𝓝 t, -1 + (1 / Real.sin (c + d * x)) ^ 2 ≠ 0 := (hS.and hCt).mono fun x h => by
    rw [e _ h.1]
    exact pow_ne_zero 2 (Toolkit.base_ne_zero_of_powDefined h.2)
  refine ⟨⟨⟨hS, hA⟩, hS, hG.mono fun x h => Or.inr ⟨h, k, by ring⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  rw [e _ hS.self_of_nhds, S4.pow_two_mul (Real.cot _), show 2 * (k : ℝ) * 2⁻¹ = k by ring]
  exact mul_comm _ _

end

section
open OSR OSR.Calculus

/-- `rubi4514r4` with the condition `d ≠ 0`. -/
def rule4_nondegenerate : CRule :=
  { rule4 with
    id := rule4.id ++ "_nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m")] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.4 #4: raising `m` by 2. -/
theorem rubi4514r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule4_nondegenerate.conditions
      rule4_nondegenerate.body
        rule4_nondegenerate.result
      rule4_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule4_nondegenerate, rule4, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.cot_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn Op1.cot (c + d * x)) (m + 2) :=
    hbb.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn Op1.cot (c + d * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => e * I.fn Op1.cot (c + d * v)) hd2.self_of_nhds
    ((chain (f := fun v => c + d * v) (Toolkit.hasDerivAt_interp_cot fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (((chain (f := fun v => c + d * v) (Toolkit.hasDerivAt_interp_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _)).mul_const
    _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * I.fn Op1.cot (c + d * t)) (m + 1) = P.pow (e * I.fn Op1.cot (c + d * t)) m
    * (e * I.fn Op1.cot (c + d * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * I.fn Op1.cot (c + d * t)) (m + 2) = P.pow (e * I.fn Op1.cot (c + d * t)) m
    * (e * I.fn Op1.cot (c + d * t)) ^ 2 :=
    K.pow_shift hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 1) = W1 at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 2) = W2 at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real :=
  rubi4514r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule4_nondegenerate_fractional_complex : rule4_nondegenerate.HoldsF
  .complex :=
  rubi4514r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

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

/-- 4.5.1.4 #3: lowering `m` by 2. -/
theorem rubi4514r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body
      rule3_nondegenerate.result rule3_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb3.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb3.self_of_nhds
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * I.fn Op1.cot (c + d * v)) hb2m.self_of_nhds
    (hco.const_mul _)).const_mul _).mul (((hcs').const_mul _).const_add _)).mul_const _).neg).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (e * I.fn Op1.cot (c + d * t)) m = V
  have hsc := cscr (c + d * t) hb3.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : e * kn = z2 at *
  generalize hw1 : m + -1 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rubi4514r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  rubi4514r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear

omit [CharZero 𝕜] in
/-- 4.5.1.4 #6: splitting into two integrals. -/
theorem r4514c6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body
      rule6.result rule6.integrals := by
  intro env _ t hF
  simp [rule6, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb3.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (e * I.fn Op1.cot (c + d * t)) m = V
  have hsc := cscr (c + d * t) hb3.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : e * kn = z2 at *
  field_simp

theorem rule6_fractional_real : rule6.HoldsF .real :=
  r4514c6_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  r4514c6_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq
    Toolkit.hasDerivAt_complex_csc_linear

omit [CharZero 𝕜] in
/-- 4.5.1.4 #10: rewriting as another integral. -/
theorem r4514c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions
      rule10_nondegenerate.body
      rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hz, ⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn .cot (c + d * x)) m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .csc (c + d * x)) k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x) := by tauto
  have e1 (x : 𝕜) (h : I.fnDefined .csc (c + d * x)) : (a + b * I.fn .csc (c + d * x)) *
      (-a + b * I.fn .csc (c + d * x)) = (a * I.fn .cot (c + d * x)) ^ 2 := by
    linear_combination b ^ 2 * cscr _ h - (1 + I.fn .cot (c + d * x) ^ 2) * hz
  have h20 := K.ne_zero _ _ hb2.self_of_nhds
  have h10 := K.ne_zero _ _ hb1.self_of_nhds
  have he0 := left_ne_zero_of_mul h10
  have hC0 := right_ne_zero_of_mul h10
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hb0 : b = 0 := by simpa using hz
    exact h20 (by simp [hb0])
  have hb4 : ∀ᶠ x in 𝓝 t, -a + b * I.fn .csc (c + d * x) ≠ 0 :=
    (hb1.and hb3).mono fun x h => right_ne_zero_of_mul (a := a + b * I.fn .csc (c + d * x)) (by
      rw [e1 x h.2]
      exact pow_ne_zero 2 (mul_ne_zero ha0 (right_ne_zero_of_mul (K.ne_zero _ _ h.1))))
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have e3 : -((2 : 𝕜) * k) = ((-(2 * k) : ℤ) : 𝕜) := by push_cast; ring
  rw [e3, e2]
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn .cot (c + d * x)) (m + (2 * k : ℤ)) :=
    hb1.mono fun x h => K.defined_add_int _ h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined (-a + b * I.fn .csc (c + d * x)) k :=
    hb4.mono fun x h => K.int_defined _ _ h
  have hb7 : ∀ᶠ x in 𝓝 t, ¬P.pow (-a + b * I.fn .csc (c + d * x)) k = 0 ∨
      P.powDefined (P.pow (-a + b * I.fn .csc (c + d * x)) k) (-1) :=
    hb4.mono fun x h => Or.inl (by rw [K.pow_int]; exact zpow_ne_zero k h)
  refine ⟨by tauto, fun Φ h1 => ⟨⟨K.int_defined _ _ ha0, K.int_defined _ _ he0⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have h40 := hb4.self_of_nhds
  rw [K.pow_add_int _ _ _ h10, eq_div_of_mul_eq h40 (e1 t hb3.self_of_nhds)]
  simp only [K.pow_int, mul_zpow, div_zpow, zpow_neg, zpow_mul]
  norm_cast
  have h3 := zpow_ne_zero k h40
  have h4 := zpow_ne_zero k (pow_ne_zero 2 he0)
  field_simp
  simp only [mul_zpow]
  ring

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  r4514c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
  r4514c10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq
    Toolkit.hasDerivAt_complex_csc_linear

/-- 4.5.1.4 #16: rewriting as another integral. -/
theorem r4514c16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body
      rule16.result rule16.integrals := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hn1 := hcs
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hbk := hb2.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.fn Op1.csc (c + d * t)) n = W
  have hsc := cscr (c + d * t) hb2.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz3 : a + b * cn = z3 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  clear hn1 hb30
  grind

theorem rule16_fractional_real : rule16.HoldsF .real :=
  r4514c16_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  r4514c16_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq
    Toolkit.hasDerivAt_complex_csc_linear

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem section4_5_1_4StatedCotSec_cot_r (u : ℝ) : Interp.real.fn .cot u = Real.cot u := rfl

theorem section4_5_1_4StatedCotSec_csc_r (u : ℝ) : Interp.real.fn .csc u = 1 / Real.sin u := rfl

theorem sec_r (u : ℝ) : Interp.real.fn .sec u = 1 / Real.cos u := rfl

theorem secDef_r (u : ℝ) : Interp.real.fnDefined .sec u ↔ Real.cos u ≠ 0 := Iff.rfl

theorem section4_5_1_4StatedCotSec_cotDef_r (u : ℝ) : Interp.real.fnDefined .cot u ↔ Real.sin u ≠ 0 := Iff.rfl

/-- 4.5.1.4 #18: `cot^(-2) = sec² - 1` where `cot ≠ 0`. -/
theorem rule18_fractional_real : rule18.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    rule18.conditions rule18.body
      rule18.result rule18.integrals
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, section4_5_1_4StatedCotSec_cot_r, section4_5_1_4StatedCotSec_csc_r, section4_5_1_4StatedCotSec_cotDef_r, sec_r,
    secDef_r] at *
  obtain ⟨-, -, -, -, rfl⟩ := hcs
  obtain ⟨⟨hS, hCt⟩, -, hA⟩ := hF
  have hC : ∀ᶠ x in 𝓝 t, Real.cos (c + d * x) ≠ 0 := (hS.and hCt).mono fun x h hc => by
    have := Toolkit.base_ne_zero_of_powDefined h.2
    rw [Real.cot_eq_cos_div_sin, hc, zero_div] at this
    exact this rfl
  have e : ∀ x, Real.sin x ≠ 0 → Real.cos x ≠ 0 →
      -1 + (1 / Real.cos x) ^ 2 = Real.sin x ^ 2 / Real.cos x ^ 2 := fun x hs hc => by
    rw [Real.sin_sq]
    field_simp
    ring
  refine ⟨⟨⟨hS, hA⟩, hC, (hS.and hC).mono fun x h => Or.inr ⟨by
    rw [e _ h.1 h.2]
    exact div_ne_zero (pow_ne_zero 2 h.1) (pow_ne_zero 2 h.2), 1, by norm_num⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have hs := hS.self_of_nhds
  have hc := hC.self_of_nhds
  rw [e _ hs hc, show -((-2 : ℝ) * 2⁻¹) = 1 by norm_num, Real.rpow_one,
    show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.cot_eq_cos_div_sin]
  field_simp

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule2_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule2.x rule2.conditions rule2.body rule2.result
      rule2.integrals rule2.substs :=
  antiderivSubstHoldsF_pair (by decide) (.csc A) fun env hc => by
    have h0d : env "d" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have he : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by simpa [evalF, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0b : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have h0m : env "m" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int (-1)) (.inv K (.mul (.var (m := "d") (by decide) (by
      decide)) (.pow_int (z := 2 * jm) K (.var (m := "b") (by decide) (by decide)) h0b (.add (.var (m
      := "m") (by decide) (by decide)) (.mul (.int (-1)) (.int 1))) (by
          rw [hm]
          push_cast
          ring)))
      (mul_ne_zero h0d (zpow_ne_zero _ h0b))))
    refine ⟨_, _, _, _, fr.line_self _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hcos : I.cos u ≠ 0 := left_ne_zero_of_mul (A.cot_eq _ ▸ fr.ne_of_pow K (o₂ := .cot) (G :=
      I.fn .cot) (fun _ _ => rfl) "m" (by decide) hF)
    have hsin : I.sin u ≠ 0 := fr.ne_of_csc A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "c" + env "d" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * (I.fn .csc) u) ≠ 0 := (congrArg (fun w => env "a" + env "b" *
      (I.fn .csc) w) hφ0) ▸ K.base_ne (m := "n") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (by decide) hF
    refine ⟨hsin, (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), (env "a" + env "b" * (I.fn
      .csc) u), (env "b"), (I.fn .csc) u, hr0, h0b, (A.csc_eq u ▸ inv_ne_zero hsin), rfl, fun N ha hb
      hc' ht hφ => ⟨0, -2 * jm, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jm : ℤ) = ((env "b") ^ (2 * jm : ℤ))⁻¹ * (env "b") ^ (0 : ℤ) from
      (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0b]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.spot_of v (1 * (I.fn .csc) u) ((I.fn .csc) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .csc) u) "x" = (I.fn .csc) u :=
      (Function.update_self ..).trans (one_mul _)
    have hT : evalF I P (Function.update env "x" v) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul
      (.var "d") (.var "x")))) = (I.fn .csc) u := congrArg ((I.fn .csc)) hφ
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
      (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * (I.fn .csc) w))) hφ).trans g2
    have vcot : evalF I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.mon 0 0 1 0 := (congrArg (I.fn .cot) hφ).trans (by simp
      [Bases.mon, hc', mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vcot hm (.shift (m := "n") (z := jm) K
      (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.to_var (hT.trans hy.symm)))) vg2
      ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, ((Fixed.inv K (.int 2) (by norm_num)) _ (.update (x := "x") (N
      := "I1") _)).1⟩, trivial⟩ (show (((env "m" + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) * P.pow (((2 :
      ℤ) : 𝕜)) ((-1 : ℤ) : 𝕜)) + env "n") = env "n" + ((jm : ℤ) : 𝕜) from (by
          rw [hm]
          push_cast
          rw [K.pow_neg_one]
          ring))))
      (.pow K ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, g1⟩ (.half K (.add (S.int_var (m := "m") hm
      (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.var fx) (.lit (-1)))) (by
      ring) (by ring) (by ring) (by ring)

theorem rule2_fractional_real : CRule.HoldsF rule2 .real :=
  rule2_substF PowerCalc.real FunCalc.real

theorem rule2_fractional_complex : CRule.HoldsF rule2 .complex :=
  rule2_substF PowerCalc.complex FunCalc.complex

theorem rule7_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule7.x rule7.conditions rule7.body rule7.result
      rule7.integrals rule7.substs :=
  antiderivSubstHoldsF_pair (by decide) (.csc A) fun env hc => by
    have h0d : env "d" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0b : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jm, hm⟩ := odd_param K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0m : env "m" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.mul (.int (-1)) (.pow_int (z := jm) K (.int (-1)) (by
      norm_num) (.mul (.add (.var (m := "m") (by decide) (by decide)) (.mul (.int (-1)) (.int 1)))
      (.inv K (.int 2) (by norm_num))) (by
          rw [hm]
          push_cast
          ring)))
      (.inv K (.mul (.var (m := "d") (by decide) (by decide)) (.pow_int (z := 2 * jm) K (.var (m :=
      "b") (by decide) (by decide)) h0b (.add (.var (m := "m") (by decide) (by decide)) (.mul (.int
      (-1)) (.int 1))) (by
          rw [hm]
          push_cast
          ring)))
      (mul_ne_zero h0d (zpow_ne_zero _ h0b))))
    refine ⟨_, _, _, _, fr.line_scaled (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "c" + env "d" * v
    have hcos : I.cos u ≠ 0 := left_ne_zero_of_mul (A.cot_eq _ ▸ fr.ne_of_pow K (o₂ := .cot) (G :=
      I.fn .cot) (fun _ _ => rfl) "m" (by decide) hF)
    have hsin : I.sin u ≠ 0 := fr.ne_of_csc A (by decide) hF
    refine ⟨hsin, (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), -1, env "b", (I.fn .csc) u,
      (neg_ne_zero.2 one_ne_zero), h0b, (A.csc_eq u ▸ inv_ne_zero hsin), rfl, fun N ha hb hc' ht hφ
      => ⟨-jm, -2 * jm + 1, ?_, ?_⟩⟩
    · rw [show N.a ^ (-jm : ℤ) = (-1) ^ (jm : ℤ) from (by rw [ha, zpow_neg, ← inv_zpow,
      inv_neg_one]), show N.b ^ (-2 * jm + 1 : ℤ) = (env "b" ^ (2 * jm : ℤ))⁻¹ * env "b" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0b]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.spot_of v (env "b" * (I.fn .csc) u) (env "b" * (I.fn .csc) u) (one_mul _)
    have hy : Function.update env "x" (env "b" * (I.fn .csc) u) "x" = env "b" * (I.fn .csc) u :=
      Function.update_self ..
    have hT : evalF I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .csc (.app2 .add
      (.var "c") (.app2 .mul (.var "d") (.var "x"))))) = env "b" * (I.fn .csc) u := congrArg (fun w
      => env "b" * (I.fn .csc) w) hφ
    have fx : Function.update env "x" (env "b" * (I.fn .csc) u) "x" = N.mon 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [Bases.mon, ha, hb, ht, mul_comm])
    have hq := (TrigPair.csc (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 - (env "b" * (I.fn .csc) u) ^ 2 = N.mon 1 2 2 0 := N.mon_of (by
          rw [ha, hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcot : evalF I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.mon 0 0 1 0 := (congrArg (I.fn .cot) hφ).trans (by simp
      [Bases.mon, hc', mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vcot hm (.of_agree (.pow (.app2 _ (S.var
      (by decide)) (.to_var (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.pow K
      (.sub_square_var K hy (S.square (m := "b") K (by decide)) q1) (.half K (.add (S.int_var (m :=
      "m") hm (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.var fx) (.lit
      (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule7_fractional_real : CRule.HoldsF rule7 .real :=
  rule7_substF PowerCalc.real FunCalc.real

theorem rule7_fractional_complex : CRule.HoldsF rule7 .complex :=
  rule7_substF PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule22_nondegenerate : CRule := { rule22 with
  id := rule22.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.var "e") (.int 0))] }

theorem rule22_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (S : ScaleLaws I P)
    (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule22_nondegenerate.conditions rule22_nondegenerate.body
        rule22_nondegenerate.result rule22_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule22_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule22_nondegenerate, rule22, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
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
  generalize env "e" = e, env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  have Ho1 := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hx1 : I.sin (c + d * x) ≠ 0 := (L.fn.cot_ne _ H1)
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show e * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹) = e * (I.cos (c + d * x) / I.sin
        (c + d * x)) by
        (generalize I.cos (c + d * x) = X2 at *; generalize I.sin
          (c + d * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hc1 : PowerIs P (e) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerIs P (I.sin (c + d * x) * (I.cos (c + d * x))⁻¹) m ((P.pow (e * (I.cos
      (c + d * x) * (I.sin (c + d * x))⁻¹)) m)⁻¹ * P.pow e m) := (Mo.mul (Mo.inv
      (PowerIs.of H2)) hc1).congr (by
      have hz0 : e ≠ 0 := hn1; have hz1 : I.cos (c + d * x) ≠ 0 :=
        (L.fn.sec_ne _ H3); have hz2 : I.sin (c + d * x) ≠ 0 := (L.fn.cot_ne _ H1); first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := I.sin (c + d * x) * (I.cos (c + d * x))⁻¹) (e := m) (r := (P.pow (e *
      (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) m)⁻¹ * P.pow e m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := e * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) (e := m + -1) (r :=
      P.pow (e * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) m * (e * (I.cos (c + d * x) * (I.sin
      (c + d * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := I.sin (c + d * x) * (I.cos (c + d * x))⁻¹) (e := m + -1) (r := (P.pow
      (e * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) m)⁻¹ * P.pow e m * (I.sin (c + d * x) *
      (I.cos (c + d * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H3, H4⟩, ⟨(L.fn.tan_of _ (L.fn.sec_ne _ H3)), hp1.1⟩, mul_ne_zero (inv_ne_zero
      ((L.pow_ne H2))) ((L.pow_ne hc1.1))⟩, ⟨⟨⟨H1, H2⟩, (L.fn.tan_of _ (L.fn.sec_ne _ H3)), hp1.1⟩,
      fun _ => FnDeriv.cot L.fn H1 rfl, fun _ => FnDeriv.tan L.fn (L.fn.tan_of _
      (L.fn.sec_ne _ H3)) rfl⟩, fun ψ => ?_⟩
  have hsd1 := S.scale (e) (e * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx2 : P.pow (e * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow e m ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : I.cos (c + d * x) ≠ 0 := (L.fn.sec_ne _ H3)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize P.pow (e * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (a + b * X2⁻¹) n = X4 at *
  generalize P.pow e m = X5 at *
  generalize X5 = X6 at *
  field_simp
  ring

theorem rule22_nondegenerate_fractional_real : rule22_nondegenerate.HoldsF .real :=
    rule22_nondegenerate_reduction Laws.real .real .real

def rule23_nondegenerate : CRule := { rule23 with
  id := rule23.id ++ "_nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add
      (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "p"))), .or (.int
      (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int
      (-1))) (.pow (.int 2) (.int (-1))))) (.gt (.var "e") (.int 0)))] }

theorem rule23_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions rule23_nondegenerate.body
        rule23_nondegenerate.result rule23_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule23_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule23_nondegenerate, rule23, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "p" = p, env "m" = m, env "a" = a,
      env "b" = b, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4, H5⟩ := hF
  have hp1 := L.shift (v := I.tan (c + d * x)) (e := p + -1) (r := P.pow (I.tan (c + d * x)) p *
      (I.tan (c + d * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hd1 : P.powDefined (e * P.pow (I.tan (c + d * x)) p) m := (show e * P.pow (I.tan
      (c + d * x)) p = e * P.pow (I.tan (c + d * x)) p by ring) ▸ H3
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (I.tan (c + d * x)) p * h)
  have hl1 : P.powDefined (e * I.tan (c + d * x)) (m * p) := Mo.nested_same H2 hd1 hn1 (fun ⟨u,
      hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + (0) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (0)) * hw⟩) (Ho1.imp (fun ⟨z,
        hz⟩ => ⟨1 * z + 0, by push_cast; linear_combination 1 * hz⟩) fun h => by
        simpa only [sub_eq_add_neg] using h) (Ho2.imp (fun ⟨z, hz⟩ => ⟨1 * z + 0,
          by push_cast; linear_combination 1 * hz⟩) fun h => by simpa only [sub_eq_add_neg] using h)
  have hp2 := L.shift (v := e * P.pow (I.tan (c + d * x)) p) (e := m + -1) (r := P.pow (e * P.pow
      (I.tan (c + d * x)) p) m * (e * P.pow (I.tan (c + d * x)) p)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := e * I.tan (c + d * x)) (e := m * p + -1) (r := P.pow (e * I.tan
      (c + d * x)) (m * p) * (e * I.tan (c + d * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H1, hl1⟩, H4, H5⟩, ⟨⟨⟨⟨H1, H2⟩, H3⟩, ⟨H1, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.tan L.fn H1 rfl, fun _ => FnDeriv.tan L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (e * I.tan (c + d * x)) (m * p) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (I.tan (c + d * x)) p ≠ 0 := (L.pow_ne H2)
  have hx3 : I.tan (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize I.tan (c + d * x) = X1 at *
  generalize I.fn .sec (c + d * x) = X2 at *
  generalize P.pow X1 p = X3 at *
  generalize P.pow (a + b * X2) n = X4 at *
  generalize P.pow (e * X3) m = X5 at *
  generalize P.pow (e * X1) (m * p) = X6 at *
  field_simp
  ring

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
    rule23_nondegenerate_reduction Laws.real .real

def rule24_nondegenerate : CRule := { rule24 with
  id := rule24.id ++ "_nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add
      (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "p"))), .or (.int
      (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int
      (-1))) (.pow (.int 2) (.int (-1))))) (.gt (.var "e") (.int 0)))] }

theorem rule24_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions rule24_nondegenerate.body
        rule24_nondegenerate.result rule24_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule24_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule24_nondegenerate, rule24, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "p" = p, env "m" = m, env "a" = a,
      env "b" = b, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4, H5⟩ := hF
  have hp1 := L.shift (v := I.fn .cot (c + d * x)) (e := p + -1) (r := P.pow (I.fn .cot
      (c + d * x)) p * (I.fn .cot (c + d * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hd1 : P.powDefined (e * P.pow (I.fn .cot (c + d * x)) p) m := (show e * P.pow (I.fn .cot
      (c + d * x)) p = e * P.pow (I.fn .cot (c + d * x)) p by ring) ▸ H3
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (I.fn .cot (c + d * x)) p * h)
  have hl1 : P.powDefined (e * I.fn .cot (c + d * x)) (m * p) := Mo.nested_same H2 hd1 hn1 (fun ⟨u,
      hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + (0) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (0)) * hw⟩) (Ho1.imp (fun ⟨z,
        hz⟩ => ⟨1 * z + 0, by push_cast; linear_combination 1 * hz⟩) fun h => by
        simpa only [sub_eq_add_neg] using h) (Ho2.imp (fun ⟨z, hz⟩ => ⟨1 * z + 0,
          by push_cast; linear_combination 1 * hz⟩) fun h => by simpa only [sub_eq_add_neg] using h)
  have hp2 := L.shift (v := e * P.pow (I.fn .cot (c + d * x)) p) (e := m + -1) (r := P.pow
      (e * P.pow (I.fn .cot (c + d * x)) p) m * (e * P.pow (I.fn .cot (c + d * x)) p)⁻¹) 1
      (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := e * I.fn .cot (c + d * x)) (e := m * p + -1) (r := P.pow (e * I.fn .cot
      (c + d * x)) (m * p) * (e * I.fn .cot (c + d * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H1, hl1⟩, H4, H5⟩, ⟨⟨⟨⟨H1, H2⟩, H3⟩, ⟨H1, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.cot L.fn H1 rfl, fun _ => FnDeriv.cot L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (e * I.fn .cot (c + d * x)) (m * p) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (I.fn .cot (c + d * x)) p ≠ 0 := (L.pow_ne H2)
  have hx3 : I.fn .cot (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize I.fn .cot (c + d * x) = X1 at *
  generalize I.fn .csc (c + d * x) = X2 at *
  generalize P.pow X1 p = X3 at *
  generalize P.pow (a + b * X2) n = X4 at *
  generalize P.pow (e * X3) m = X5 at *
  generalize P.pow (e * X1) (m * p) = X6 at *
  field_simp
  ring

theorem rule24_nondegenerate_fractional_real : rule24_nondegenerate.HoldsF .real :=
    rule24_nondegenerate_reduction Laws.real .real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14_source.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))) rule14_source.body)
      rule14_source.result rule14_source.integrals := by
  refine L.reduction (derivative% rule14_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  have H4 := hc
  obtain ⟨H6, ⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : I.root (e * I.fn .cot (c + d * x)) 2 ≠ 0 := fun h => H10 (by linear_combination (a + b * I.fn .csc (c + d * x)) * h)
  have hn2 := L.of_root_ne H8 hn1
  have H2 : e ≠ 0 := fun h => hn2 (by rw [h, zero_mul])
  have hn3 : I.fn .cot (c + d * x) ≠ 0 := fun h => hn2 (by linear_combination e * h)
  have hn5 : e * I.fn .cot (c + d * x) ≠ 0 := by
    rw [show e * I.fn .cot (c + d * x) = I.fn .cot (c + d * x) * e by ring]
    exact mul_ne_zero (hn3) (H2)
  have hn7 : a * I.sin (c + d * x) + b ≠ 0 := fun h => H6 (by linear_combination h)
  have hn8 : I.root (e * I.fn .cot (c + d * x)) 2 * (b + a * I.sin (c + d * x)) ≠ 0 := by
    rw [show I.root (e * I.fn .cot (c + d * x)) 2 * (b + a * I.sin (c + d * x)) = I.root (e * I.fn .cot (c + d * x)) 2 * (a * I.sin (c + d * x) + b) by ring]
    exact mul_ne_zero ((L.root_ne H8 hn5)) (hn7)
  refine ⟨⟨⟨⟨H7, H8⟩, (L.root_ne H8 hn5)⟩, ⟨H7, H8⟩, hn8⟩, ⟨H4, H4⟩, ?_⟩
  refine eq_of_relation ((b * I.fn .csc (c + d * x)) / (I.root (e * I.fn .cot (c + d * x)) 2 * (a + b * I.fn .csc (c + d * x)) * (a * I.sin (c + d * x) + b))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.fn.csc_ne_zero H9)
  have hx2 : I.root (e * I.fn .cot (c + d * x)) 2 ≠ 0 := (L.root_ne H8 hn5)
  have hn9 : a + b * I.fn .csc (c + d * x) ≠ 0 := fun h => H10 (by linear_combination I.root (e * I.fn .cot (c + d * x)) 2 * h)
  have hn10 : a + b * I.fn .csc (c + d * x) ≠ 0 := fun h => hn9 (by linear_combination h)
  rw [show a * I.sin (c + d * x) + b = b + a * I.sin (c + d * x) by ring]
  generalize I.fn .cot (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize I.root (e * X1) 2 = X3 at *
  generalize I.fn .csc (c + d * x) = X4 at *
  generalize eD1 : b + a * X2 = D1 at *
  generalize eD2 : a + b * X4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule14_source_v2fractional_real : CRule.HoldsFX rule14_source.heads rule14_source .real :=
  ⟨by simp [Supported, rule14_source.heads], fun E _ => ⟨excludedIsolatedF_sine_sum (FunCalc.realWith E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))⟩,
    ((rule14_source_reduction (Laws.realWith E)).away_one _)⟩⟩

theorem rule14_source_v2fractional_complex : CRule.HoldsFX rule14_source.heads rule14_source .complex :=
  ⟨by simp [Supported, rule14_source.heads], fun E _ => ⟨excludedIsolatedF_sine_sum (FunCalc.complexWith E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))⟩,
    ((rule14_source_reduction (Laws.complexWith E)).away_one _)⟩⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem rule14_source_real : rule14_source.Holds .real := by
  apply Toolkit.pointwise rule14_source.body (rule14_source.integrals[0]!).2 (rule14_source.integrals[1]!).2 (Toolkit.firstCoeff rule14_source.result) (Toolkit.secondCoeff rule14_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule14_source.conditions[0]! ∈ rule14_source.conditions by simp [rule14_source, rule14_source])
  normalise [rule14_source, rule14_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "e" * (Real.cot ((env "c" + (env "d" * w))))))
  solve_linear



end

end OSR.Rubi.S4_5_1_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_5_1_4.rule12_real : OSR.Rubi.S4_5_1_4.rule12.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_4.rule12_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_4.rule12, OSR.Rubi.S4_5_1_4.rule12_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_4.rule12_nondegenerate_real

theorem OSR.Rubi.S4_5_1_4.rule13_fractional_complex : OSR.Rubi.S4_5_1_4.rule13.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_4.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_4.rule13, OSR.Rubi.S4_5_1_4.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_4.rule13_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_4.rule13_fractional_real : OSR.Rubi.S4_5_1_4.rule13.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_4.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_4.rule13, OSR.Rubi.S4_5_1_4.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_4.rule13_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_4.rule3_listRule3_fractional_complex : OSR.Rubi.S4_5_1_4.rule3_listRule3.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_4.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_4.rule3_listRule3, OSR.Rubi.S4_5_1_4.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S4_5_1_4.rule3_listRule3])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_5_1_4.rule3_listRule3])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_5_1_4.rule3_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_4.rule3_listRule3_fractional_real : OSR.Rubi.S4_5_1_4.rule3_listRule3.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_4.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_4.rule3_listRule3, OSR.Rubi.S4_5_1_4.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S4_5_1_4.rule3_listRule3])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_5_1_4.rule3_listRule3])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_4.rule3_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_4.rule3_listRule3_real : OSR.Rubi.S4_5_1_4.rule3_listRule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_4.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_4.rule3_listRule3, OSR.Rubi.S4_5_1_4.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S4_5_1_4.rule3_listRule3])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_5_1_4.rule3_listRule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_4.rule3_nondegenerate_real

theorem OSR.Rubi.S4_5_1_4.rule4_fractional_complex : OSR.Rubi.S4_5_1_4.rule4.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_4.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_4.rule4, OSR.Rubi.S4_5_1_4.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_4.rule4_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_4.rule4_fractional_real : OSR.Rubi.S4_5_1_4.rule4.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_4.rule4_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_4.rule4, OSR.Rubi.S4_5_1_4.rule4_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_4.rule4_nondegenerate_fractional_real

