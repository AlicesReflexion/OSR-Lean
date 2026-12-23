module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_12.Proofs4
public import OSR.Rubi.C4.S4_1_2_1.Proofs2
public import OSR.Rubi.C4.S4_5.Lemmas
public import OSR.Rubi.C4.S4_5_10.Stated
public import OSR.Rubi.C4.S4_5_11.Stated
public import OSR.Rubi.C4.S4_5_1_1.Stated
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rubi.C4.S4_5_1_3.Stated
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.Secant
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.WeakerConditions
public import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_1_2

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology

end

section
open Calculus

def rule81 : CRule := { Toolkit.rubi4512r80 with
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_z 2)) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_z 2)))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z
    0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 3) (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Toolkit.Statements.Helpers.integrationBounds_mul
    (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")) (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "m")))), (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m"))
    (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology
local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval,
    recEnv, Real.sin_pi_div_two, Real.sqrt_pos])

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rule84_real : rule84.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [show rule84.x="x" by rfl,rule84,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [show rule84.x="x" by rfl,rule84,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have q0 : intValue? (env "m"+env "n") = some (m+n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) rule84.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ (n<0 → env "d"≠0) ∧ (m<0 → env "a"+env "b"*(Real.sin (env "e"+env "f"*v))⁻¹ ≠ 0) := by
    norm_num [show rule84.x="x" by rfl,rule84,Defined,eval,Interp.real,recEnv,hm,hn,q0,Fn.sec,Fn.csc] at hv
    tauto
  have bin (v:ℝ) (hsn:Real.sin (env "e"+env "f"*v) ≠ 0) : env "b"+env "a"*Real.sin (env "e"+env "f"*v)=(env "a"+env "b"*(Real.sin (env "e"+env "f"*v))⁻¹)*Real.sin (env "e"+env "f"*v) := by
    field_simp [hsn]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [show rule84.x="x" by rfl,rule84,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    change Defined .real (Function.update env "x" v) _
    have pp := point v hv
    have B := bin v pp.1
    norm_num [show rule84.x="x" by rfl,rule84,Defined,eval,Interp.real,recEnv,hm,hn,q0,Fn.sec,Fn.csc] at hv ⊢
    rw [B]
    have hp := zpow_ne_zero (m+n) pp.1
    simp only [ne_eq,mul_eq_zero,not_or] at *
    tauto
  · filter_upwards [source] with v hv
    norm_num [show rule84.x="x" by rfl,rule84,Defined,eval,Interp.real,recEnv,hm,hn,q0,Fn.sec,Fn.csc] at hv ⊢
    tauto
  · have slope := slopes _ (show rule84.integrals[0]! ∈ rule84.integrals by simp [rule84,rule84])
    norm_num [show rule84.x="x" by rfl,rule84,Defined,eval,Interp.real,recEnv,hm,hn,q0,Fn.sec,Fn.csc] at slope ⊢
    apply ((slope.const_mul ((env "d")^n)).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [source] with v hv
      have H := (point v hv).1
      simp only [mul_zpow,inv_zpow]
      field_simp [zpow_ne_zero _ H]
    · have H := (point t source.self_of_nhds).1
      rw [bin t H]
      simp only [mul_zpow, inv_zpow,zpow_add₀ H,mul_inv_rev]
      field_simp [zpow_ne_zero _ H]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rule78_nondegenerate : CRule := { rule78 with id := rule78.id ++ "_nondegenerate",conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0)), (.ne (.var "a") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

theorem lp52ElementaryRoot6_algebra (a b d f N S C J Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:N≠0) (hsq:Q^2=(a+b*J)) (circle:S^2+C^2=1) (ha:a≠0) (hd:d≠0) (hs:S≠0) (hinv:J*S=1) :
    ((((((-S*f)*(W*(d*J)^1))+(C*((N+(1))*(W*(d*J)^0)*((d*J)*(-f*(C*J))))))*Q)+((C*(W*(d*J)^1))*((1/(2*Q))*((b*J)*(-f*(C*J))))))*((a*d*f*N)⁻¹)) + ((1:ℝ)*(((2:ℝ)*a*d*N)⁻¹))*((W*(d*J)^1)*(Q⁻¹)*(((-1:ℝ)*b*(((2:ℝ)*N)+(1:ℝ)))+((2:ℝ)*a*(N+(1:ℝ))*J)+(b*(((2:ℝ)*N)+(3:ℝ))*(J^2))))=((W*(d*J)^0)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem rule78_nondegenerate_real : rule78_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rule78_nondegenerate,rule78,Defined,eval,Interp.real,recEnv,hn] at H
  have en := (intValue?_eq _ _).1 hn
  have i5 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rule78.conditions[0]! ∈ rule78_nondegenerate.conditions by simp [rule78,rule78_nondegenerate])
  norm_num [rule78,Cond.Holds,Defined,eval,Interp.real] at g0
  have g1 := gs _ (show rule78.conditions[1]! ∈ rule78_nondegenerate.conditions by simp [rule78,rule78_nondegenerate])
  norm_num [rule78,Cond.Holds,Defined,eval,Interp.real] at g1
  have bound : n < -1 := by rw [en] at g1;exact_mod_cast g1
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule78_nondegenerate.conditions by simp [rule78_nondegenerate,rule78])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have ha := gs _ (show (.ne (.var "a") (.int 0)) ∈ rule78_nondegenerate.conditions by simp [rule78_nondegenerate,rule78])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at ha
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) rule78.body) :
      0<((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*z))) ∧ (Real.sin (env "e"+env "f"*z))≠0 ∧ (n<0 → (env "d"*Fn.csc (env "e"+env "f"*z))≠0) := by
    norm_num [rule78_nondegenerate,rule78,Defined,eval,Interp.real,recEnv,hn,i5] at hw
    have nonneg : 0≤((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*z))) := by tauto
    have sq : Real.sqrt ((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*z)))≠0 := by tauto
    exact ⟨(Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sq))),(by tauto),(by grind)⟩
  have H := point t source.self_of_nhds
  have hd : env "d"≠0 := (mul_ne_zero_iff.mp (H.2.2 (by omega))).1
  have hN : (env "n")≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule78,rule78_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rule78_nondegenerate,rule78,Defined,eval,Interp.real,recEnv,hn,i5] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rule78_nondegenerate,rule78,Defined,eval,Interp.real,recEnv,hn,i5] at hz ⊢
    grind
  · have slope := slopes _ (show rule78.integrals[0]! ∈ rule78_nondegenerate.integrals by simp [rule78,rule78_nondegenerate])
    norm_num [rule78_nondegenerate,rule78,Defined,eval,Interp.real,recEnv,hn,i5,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cosD := phase.cos
    have varD := OSR.Lp46Elementary.cscSlope phase (env "d") H.2.1
    have binD := (OSR.Lp46Elementary.cscSlope phase (env "b") H.2.1).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := OSR.Lp41ShiftedPower.next_deriv varD (n+(0)) (fun h => by dsimp; grind)
    rw [show (n+(0))+1=n+(1) by omega] at powD
    have D := ((((cosD.mul powD).mul rootD).mul_const (((env "a")*(env "d")*(env "f")*(env "n"))⁻¹))).add ((slope.const_mul ((1:ℝ)*(((2:ℝ)*(env "a")*(env "d")*(env "n"))⁻¹))))
    convert D using 1
    all_goals try (funext z; dsimp [Function.comp]; ring)
    all_goals
      try simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply] at *
      try simp only [add_zero,zero_add,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at *
      have st5 := OSR.Lp41ShiftedPower.next (env "d"*Fn.csc (env "e"+env "f"*t)) n (fun h => by grind)
      simp only [st5]
      rw [←en]
      generalize hW : (env "d"*Fn.csc (env "e"+env "f"*t))^n = W
      have A := lp52ElementaryRoot6_algebra (env "a") (env "b") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (Fn.csc (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) ha hd H.2.1 (by dsimp [Fn.csc];field_simp [H.2.1])
      simp only [Real.cot_eq_cos_div_sin,Fn.csc,one_div,div_eq_mul_inv,mul_inv_rev,Function.comp_apply] at *
      convert A.symm using 1 <;> ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
open Calculus

def rule82 : CRule := { Toolkit.rubi4512r81 with
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_z 2)) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_z 2)))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z
    (-1))), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z 1)), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 3) (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_v "n"))
    (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "m")))), (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v
    "n")) (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_four _root_.OSR.Toolkit.iv5 _root_.OSR.Toolkit.iv6 _root_.OSR.Toolkit.iv7 _root_.OSR.Toolkit.iv8 _root_.OSR.Toolkit.iv9 _root_.OSR.Toolkit.iv10 _root_.OSR.Toolkit.iv11 _root_.OSR.Toolkit.iv12 _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_three _root_.OSR.Toolkit.intValue_neg_four _root_.OSR.Toolkit.intValue_neg_five _root_.OSR.Toolkit.intValue_neg_six _root_.OSR.Toolkit.intValue_neg_seven _root_.OSR.Toolkit.intValue_neg_eight _root_.OSR.Toolkit.intValue_neg_nine _root_.OSR.Toolkit.intValue_neg_ten _root_.OSR.Toolkit.intValue_neg_eleven _root_.OSR.Toolkit.intValue_neg_twelve _root_.OSR.Toolkit.intValue_ofNat _root_.OSR.Toolkit.intValue_neg_ofNat
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.2 #84: rewriting as the same integral. -/
theorem rubi4512r84_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule85.conditions
      rule85.body rule85.result
      rule85.integrals := by
  intro env _ t hF
  simp [rule85, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule85_fractional_real : rule85.HoldsF .real :=
  rubi4512r84_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule85_fractional_complex : rule85.HoldsF .complex :=
  rubi4512r84_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi4512r79` with the conditions `b ≠ 0`, `f ≠ 0` and `m + n - 1 ≠ 0`. -/
def rule80_nondegenerate : CRule :=
  { rule80 with
    id := rule80.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 3),
    .or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "n"))),
    .or (.nint (.var "m")) (.ge (.int 2) (.var "m"))] ++ [.ne (.var "b") (.int 0), .ne
      (.var "f") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int
      (-1)) (.int 1))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #79: lowering `n` by 3. -/
theorem rubi4512r79Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule80_nondegenerate.conditions
      rule80_nondegenerate.body
        rule80_nondegenerate.result
      rule80_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule80_nondegenerate, rule80, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, ho1, -, -, -, hn2, hn3, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn Op1.csc (e + f * x)) (n + (-3)) :=
    hbd.mono fun x h => K.defined_of_eq (-3) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hd2.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hd1.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m * (a + b * I.fn Op1.csc (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.fn Op1.csc (e + f * t)) (n + (-3)) = P.pow (d * I.fn Op1.csc (e + f * t))
    n / (d * I.fn Op1.csc (e + f * t)) ^ 3 := by
    rw [K.pow_shift hbd0 n (n + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-3)) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W3 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule80_nondegenerate_fractional_real : rule80_nondegenerate.HoldsF .real
  :=
  rubi4512r79Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule80_nondegenerate_fractional_complex : rule80_nondegenerate.HoldsF
  .complex :=
  rubi4512r79Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #82: splitting into two integrals. -/
theorem rubi4512r82_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule83.conditions
      rule83.body rule83.result
      rule83.integrals := by
  intro env hcs t hF
  simp [rule83, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have hn1 := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbd0 := fc.csc_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne hbe.self_of_nhds (K.ne_of_closed_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1 h2
  simp only [fc.csc_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = z1 at *
  generalize I.root (d * (I.sin (e + f * t))⁻¹) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz3 : a + b * sn1⁻¹ = z3 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule83_fractional_real : rule83.HoldsF .real :=
  rubi4512r82_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real FunCalc.real

theorem rule83_fractional_complex : rule83.HoldsF .complex :=
  rubi4512r82_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex FunCalc.complex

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

/-- 4.5.1.2 #78: raising `n` by 1. -/
theorem r4512c78Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    AntiderivRecHoldsF I P "x" rule78_nondegenerate.conditions
      rule78_nondegenerate.body
      rule78_nondegenerate.result rule78_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule78_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hl, -, hf, ha⟩ := hcs
  have hn := (ord.2 _ hl).1
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn .csc (e + f * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by tauto
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 := by
    have h : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
        P.powDefined (I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) := by tauto
    exact h.mono fun x h => K.ne_of_closed_neg_one h
  have hb3 := hb2.mono fun x h => cotd _ h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd0 := left_ne_zero_of_mul hb10
  have hu0 := right_ne_zero_of_mul hb10
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine ((((Toolkit.hasDerivAt_interp_cos_linear trig e f t).mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn .csc (e + f * v))
    hb1p.self_of_nhds (hcs'.const_mul _))).mul
      hRt).mul_const _ |>.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  have hs0 := cscne _ hb2.self_of_nhds
  have hsc := trig.2.2 (e + f * t)
  simp only [cot, tri.2.2.1] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = R at *
  generalize I.sin (e + f * t) = s at *
  generalize I.cos (e + f * t) = c at *
  have hR2 : b = (R ^ 2 - a) * s := by
    rw [hR]
    field_simp
    ring
  clear hR hRd hRt hb1 hb2 hb3 hr hr1 hcs' hco
  generalize hw : 2 * n + 3 = w at *
  field_simp
  subst hw
  grind

theorem rule78_nondegenerate_fractional_real : rule78_nondegenerate.HoldsF .real :=
  r4512c78Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear
    Toolkit.real_root_two_facts Toolkit.real_ne_of_one_lt_or_lt_neg_one Toolkit.real_sin_ne_zero_of_csc_defined Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_cot_eq

theorem rule78_nondegenerate_fractional_complex : rule78_nondegenerate.HoldsF .complex :=
  r4512c78Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq
    Toolkit.hasDerivAt_complex_csc_linear Toolkit.complex_root_two_facts Toolkit.complex_ne_of_one_lt_or_lt_neg_one Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients Toolkit.complex_cot_eq

/-- 4.5.1.2 #84 fails: at `a = 1`, `b = f = m = 0`, `d = e = -1`, `n = 1/2` the integrand is a
  constant, but the
integral contains the square root of the negative number `sin (-1)`. -/
theorem rule84_fractional_counterexample_real :
    ¬rule84.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "d" ∨ s = "e" then -1 else
    if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hcs : ∀ c ∈ rule84.conditions, CondF Interp.real PowerExt.real env c := by
    simp [rule84, CondF, DefinedF, evalF, PowerExt.real, Interp.real, env]
    exact ⟨⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq _ _).2
      (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) rule84.body := by
    simp [rule84, DefinedF, evalF, PowerExt.real, Interp.real, env,
      Function.update]
    have hc : Fn.csc (-1) < 0 := by
      simp only [Fn.csc, Real.sin_neg]
      rw [div_neg, neg_lt_zero]
      positivity
    exact ⟨⟨hs1.ne', Or.inl hc⟩, hs1.ne'⟩
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule84, DefinedF, evalF, PowerExt.real, Interp.real, env, Function.update]
    at hI
  rcases hI with ⟨-, h | ⟨-, k, hk⟩, -⟩
  · linarith
  · exact Toolkit.real_half_ne_intCast k hk

/-- 4.5.1.2 #84 over `ℂ` fails: at `a = 1`, `b = f = m = 0`, `d = e = -1`, `n = 1/2` the integrand
  is a constant, but the
integral contains the square root of the negative number `sin (-1)`. -/
theorem rule84_fractional_counterexample_complex :
    ¬rule84.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "d" ∨ s = "e" then -1 else
    if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hcs : ∀ c ∈ rule84.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule84, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env]
    exact ⟨⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq _ _).2
      (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule84.body := by
    simp [rule84, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
    have h1 : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    have hc : -FnC.csc (-1) = (((Real.sin 1)⁻¹ : ℝ) : ℂ) := by
      simp only [FnC.csc, Complex.sin_neg, h1]
      push_cast
      rw [div_neg, neg_neg, one_div]
    have h2 : Complex.sin 1 ≠ 0 := by rw [h1]; exact_mod_cast hs1.ne'
    refine ⟨⟨h2, Or.inl ?_⟩, h2⟩
    rw [hc]
    exact Complex.ofReal_mem_slitPlane.2 (inv_pos.2 hs1)
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule84, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
    Function.update] at hI
  rcases hI with ⟨-, h | ⟨-, k, hk⟩, -⟩
  · have h1 : -Complex.sin 1 = ((-Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.ofReal_mem_slitPlane] at h
    linarith
  · exact Toolkit.complex_half_ne_intCast k hk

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
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule79_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule79.conditions rule79.body rule79.result rule79.integrals := by
  refine L.reduction (derivative% rule79) rfl (by decide) fun env hc x hF => ?_
  simp only [rule79, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  replace H7 := H7.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.half_pow (v := a + b * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))) 1 H7
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : (k1 : 𝕜) ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 2
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' =>
      (by norm_num : (-2 : 𝕜) ≠ 0) (by linear_combination h0 - (-2) * Ho1'))
  have hn3 : f * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2) = (f * (k1 : 𝕜)) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (H4) (hn2)) (by norm_num)
  have hn4 : 2 * d * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show 2 * d * ((k1 : 𝕜) / 2) = d * (k1 : 𝕜) by (field_simp <;> ring)]
    exact mul_ne_zero (H5) (hn2)
  refine ⟨⟨⟨⟨H8, hp3.1⟩, ⟨H8, hr1⟩, (L.root_ne hr1 (L.pow.ne_zero _ _ H7))⟩, H8, H8⟩,
      ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H8, hr1⟩, H8, H9⟩, hn3⟩, hn4⟩,
      ⟨fun _ => FnDeriv.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FnDeriv.csc L.fn H8 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      fun _ => FnDeriv.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * a * I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a * (k1 : 𝕜) + 2 * a + b * I.fn .csc (e + f * x) *
      (k1 : 𝕜) + 3 * b * I.fn .csc (e + f * x)))) / ((k1 : 𝕜) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_csc (L.fn.csc_ne _ H6)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_relation ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.fn .csc
      (e + f * x) * (a ^ 2 * I.fn .csc (e + f * x) * (k1 : 𝕜) + 2 * a ^ 2 * I.fn .csc
      (e + f * x) + a * b * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜) + 3 * a * b * I.fn .csc
      (e + f * x) ^ 2 + a * b * (k1 : 𝕜) - a * b + b ^ 2 * I.fn .csc (e + f * x) * (k1 : 𝕜)))) /
      ((k1 : 𝕜) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc
      (e + f * x)))) hs1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H7))
  have hx3 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule79_fractional_real : rule79.HoldsF .real := rule79_reduction Laws.real .real

theorem rule79_fractional_complex : rule79.HoldsF .complex := rule79_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 4.5.1.2 #84 with a positive `d` or an integer exponent `n`. -/
def rule84_nondegenerate : CRule := {rule84 with
  id := rule84.id ++ "_nondegenerate"
  conditions := rule84.conditions ++ [.or (.int (.var "n")) (.gt (.var "d") (.int 0))]}

theorem rule84_nondegenerate_weight (L : Laws I P) (U : Unscale I P) (V : PowerInv I P) :
    AntiderivRecHoldsF I P "x" rule84_nondegenerate.conditions rule84_nondegenerate.body
        rule84_nondegenerate.result rule84_nondegenerate.integrals := by
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  have hb := (L.cond env _).1 (hc (.or (.int (.var "n")) (.gt (.var "d") (.int 0))) (by
      simp [rule84_nondegenerate]))
  have hm := (L.cond env _).1 (hc (.int (.var "m")) (by simp [rule84_nondegenerate, rule84]))
  simp only [rule84_nondegenerate, rule84, L.read] at hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hb hm hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "n" = n at *
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨⟨hs, h1⟩, -, h2⟩ := hF
  have hs0 := L.fn.csc_ne _ hs
  have inv : ∀ w, P.powDefined (d * I.fn .csc w) n → P.powDefined (I.sin w) n ∧
      P.pow (I.sin w) n * P.pow (d * I.fn .csc w) n = P.pow d n := by
    intro w hw
    obtain ⟨h3, h4⟩ := U.split L.alg hb hw
    obtain ⟨h5, h6⟩ := V.inv _ _ h3
    rw [L.fn.csc_eq, inv_inv] at h5 h6
    have h8 := L.alg.mul_int _ _ (-1) h5
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg] at h8
    refine ⟨h8.1, ?_⟩
    rw [h4, h8.2, h6, L.fn.csc_eq]
    have := L.alg.ne_zero _ _ (L.fn.csc_eq w ▸ h3)
    rw [zpow_neg_one, mul_left_comm, inv_mul_cancel₀ this, mul_one]
  obtain ⟨h3, h4⟩ := inv _ h1
  have h5 := L.alg.ne_zero _ _ h3
  have h6 := L.pow.ne_zero _ _ h2
  have h7 : a + b * I.fn .csc (e + f * x) =
      (b + a * I.sin (e + f * x)) * (I.sin (e + f * x))⁻¹ := by
    rw [L.fn.csc_eq]; field_simp; ring
  have h8 : b + a * I.sin (e + f * x) ≠ 0 := left_ne_zero_of_mul (h7 ▸ h6)
  have h9 := L.pow.pow_eq k hs0 (q := k + n) (add_comm _ _)
  have h10 := zpow_ne_zero k hs0
  refine ⟨⟨h3, hs, h1⟩, ⟨L.pow.int_defined _ k h8, L.pow.defined_of_eq k h3 (add_comm _ _),
    by rw [h9]; exact mul_ne_zero h5 h10⟩, ?_, ?_⟩
  · rw [h7, h9, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
    field_simp
  · have hd : ContinuousAt (fun w => d * I.fn .csc (e + f * w)) x := by
      have h := ((L.fn.sin _).comp x (hasStrictDerivAt_affine e f x).hasDerivAt).continuousAt
      simp only [L.fn.csc_eq]
      exact continuousAt_const.mul (h.inv₀ hs0)
    refine (hasDerivAt_const x (P.pow d n)).congr_of_eventuallyEq ?_
    filter_upwards [hd.eventually (L.pow.defined_nhds _ _ h1)] with w hw
    exact (inv _ hw).2

theorem rule84_nondegenerate_fractional_real : rule84_nondegenerate.HoldsF .real :=
  rule84_nondegenerate_weight Laws.real Unscale.real (PowerInv.real .none)

theorem rule84_nondegenerate_fractional_complex : rule84_nondegenerate.HoldsF .complex :=
  rule84_nondegenerate_weight Laws.complex Unscale.complex (PowerInv.complex .none)

end

end OSR.Rubi.S4_5_1_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_5_1_2.rule78_fractional_complex : OSR.Rubi.S4_5_1_2.rule78.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule78_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule78, OSR.Rubi.S4_5_1_2.rule78_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule78_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule78_fractional_real : OSR.Rubi.S4_5_1_2.rule78.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule78_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule78, OSR.Rubi.S4_5_1_2.rule78_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule78_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule78_real : OSR.Rubi.S4_5_1_2.rule78.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule78_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule78, OSR.Rubi.S4_5_1_2.rule78_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule78_nondegenerate_real
