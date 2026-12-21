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
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp46ElementarySlopes
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_12.Proofs4
public import OSR.Rubi.C4.S4_1_2_1.Proofs2
public import OSR.Rubi.C4.S4_5.Lemmas
public import OSR.Rubi.C4.S4_5_1.Lemmas
public import OSR.Rubi.C4.S4_5_10.Stated
public import OSR.Rubi.C4.S4_5_11.Stated
public import OSR.Rubi.C4.S4_5_1_1.Stated
public import OSR.Rubi.C4.S4_5_1_2.Lemmas
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rubi.C4.S4_5_1_3.Stated
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec193
public import OSR.Toolkit.LocalSimp.BoundsBX
public import OSR.Toolkit.LocalSimp.IntegrationBounds
public import OSR.Toolkit.LocalSimp.Lp47ElementaryPowers
public import OSR.Toolkit.LocalSimp.Lp52ElementaryRepairs
public import OSR.Toolkit.LocalSimp.Lp52ElementaryRoot6
public import OSR.Toolkit.LocalSimp.Lp52ElementaryWitnesses
public import OSR.Toolkit.LocalSimp.RealSourcesB
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4StatedVariantProofs
public import OSR.Toolkit.Section4_5StatedMore
public import OSR.Toolkit.Section4_5_1
public import OSR.Toolkit.Section4_7StatedCounterexamplesMore
public import OSR.Toolkit.SourceWitness
public import OSR.Toolkit.Statements.IntegrationBounds

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_1_2

section
attribute [local simp] _root_.OSR.Toolkit.int_neg2 _root_.OSR.Toolkit.int_neg1 _root_.OSR.Toolkit.int_3 _root_.OSR.Toolkit.int_2 _root_.OSR.Toolkit.int_1 _root_.OSR.Toolkit.int_0
open OSR OSR.Calculus Filter Topology

noncomputable def cosecantEnv (s : String) : ℝ :=
  if s = "e" then Real.pi / 2 else if s = "a" ∨ s = "d" ∨ s = "m" ∨ s = "n" then 1 else 0

end

section
open Calculus

def rule81 : CRule := { Toolkit.rubi4512r80 with
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_z 2)) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_z 2)))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z
    0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 3) (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Toolkit.Statements.Helpers.integrationBounds_mul
    (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")) (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "m")))), (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m"))
    (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n"))))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.int_neg2 _root_.OSR.Toolkit.int_neg1 _root_.OSR.Toolkit.int_3 _root_.OSR.Toolkit.int_2 _root_.OSR.Toolkit.int_1 _root_.OSR.Toolkit.int_0
open OSR OSR.Calculus Filter Topology
local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval,
    recEnv, Real.sin_pi_div_two, Real.sqrt_pos])

/-- counterexample: over ℝ, at x=1 with a=1, b=0, d=1, e=pi/2, f=0, m=1, n=1, other parameters 0. The source conditions hold and the integrand is defined near x=1. The result is undefined because f*(m+n-1) vanishes (Lean theorem OSR.BoundsBX.rubi_4_5_1_2_r80_refuted_real). -/
theorem rule81_counterexample_real : ¬ rule81.Holds .real := by
  apply S4_1_12.badOutput Interp.real rule81 cosecantEnv 1
  · intro i hi
    simp only [rule81, Toolkit.rubi4512r80, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · defined_at rule81 Toolkit.rubi4512r80 cosecantEnv Interp.real
  · apply Eventually.of_forall
    intro w
    defined_at rule81 Toolkit.rubi4512r80 cosecantEnv Interp.real
  · intro Φ
    defined_at rule81 Toolkit.rubi4512r80 cosecantEnv Interp.real

end

section
attribute [local simp] _root_.OSR.Toolkit.lp47ElementaryPowers_intZ _root_.OSR.Toolkit.lp47ElementaryPowers_intTh _root_.OSR.Toolkit.lp47ElementaryPowers_intT _root_.OSR.Toolkit.lp47ElementaryPowers_intS _root_.OSR.Toolkit.lp47ElementaryPowers_intO _root_.OSR.Toolkit.lp47ElementaryPowers_intM6 _root_.OSR.Toolkit.lp47ElementaryPowers_intM4 _root_.OSR.Toolkit.lp47ElementaryPowers_intM3 _root_.OSR.Toolkit.lp47ElementaryPowers_intM2 _root_.OSR.Toolkit.lp47ElementaryPowers_intM1 _root_.OSR.Toolkit.lp47ElementaryPowers_intF _root_.OSR.Toolkit.lp47ElementaryPowers_cintZ _root_.OSR.Toolkit.lp47ElementaryPowers_cintTh _root_.OSR.Toolkit.lp47ElementaryPowers_cintT _root_.OSR.Toolkit.lp47ElementaryPowers_cintS _root_.OSR.Toolkit.lp47ElementaryPowers_cintO _root_.OSR.Toolkit.lp47ElementaryPowers_cintM6 _root_.OSR.Toolkit.lp47ElementaryPowers_cintM4 _root_.OSR.Toolkit.lp47ElementaryPowers_cintM3 _root_.OSR.Toolkit.lp47ElementaryPowers_cintM2 _root_.OSR.Toolkit.lp47ElementaryPowers_cintM1 _root_.OSR.Toolkit.lp47ElementaryPowers_cintF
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
attribute [local simp] _root_.OSR.Toolkit.lp52ElementaryRepairs_intZ _root_.OSR.Toolkit.lp52ElementaryRepairs_intTh _root_.OSR.Toolkit.lp52ElementaryRepairs_intT _root_.OSR.Toolkit.lp52ElementaryRepairs_intS _root_.OSR.Toolkit.lp52ElementaryRepairs_intO _root_.OSR.Toolkit.lp52ElementaryRepairs_intM6 _root_.OSR.Toolkit.lp52ElementaryRepairs_intM4 _root_.OSR.Toolkit.lp52ElementaryRepairs_intM3 _root_.OSR.Toolkit.lp52ElementaryRepairs_intM2 _root_.OSR.Toolkit.lp52ElementaryRepairs_intM1 _root_.OSR.Toolkit.lp52ElementaryRepairs_intF _root_.OSR.Toolkit.lp52ElementaryRepairs_cintZ _root_.OSR.Toolkit.lp52ElementaryRepairs_cintTh _root_.OSR.Toolkit.lp52ElementaryRepairs_cintT _root_.OSR.Toolkit.lp52ElementaryRepairs_cintS _root_.OSR.Toolkit.lp52ElementaryRepairs_cintO _root_.OSR.Toolkit.lp52ElementaryRepairs_cintM6 _root_.OSR.Toolkit.lp52ElementaryRepairs_cintM4 _root_.OSR.Toolkit.lp52ElementaryRepairs_cintM3 _root_.OSR.Toolkit.lp52ElementaryRepairs_cintM2 _root_.OSR.Toolkit.lp52ElementaryRepairs_cintM1 _root_.OSR.Toolkit.lp52ElementaryRepairs_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rule78_nondegenerate : CRule := { rule78 with id := rule78.id ++ "_nondegenerate",conditions := rule78.conditions ++ [(.ne (.var "f") (.int 0)), (.ne (.var "a") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp52ElementaryRoot6_intZ _root_.OSR.Toolkit.lp52ElementaryRoot6_intTh _root_.OSR.Toolkit.lp52ElementaryRoot6_intT _root_.OSR.Toolkit.lp52ElementaryRoot6_intS _root_.OSR.Toolkit.lp52ElementaryRoot6_intO _root_.OSR.Toolkit.lp52ElementaryRoot6_intM6 _root_.OSR.Toolkit.lp52ElementaryRoot6_intM4 _root_.OSR.Toolkit.lp52ElementaryRoot6_intM3 _root_.OSR.Toolkit.lp52ElementaryRoot6_intM2 _root_.OSR.Toolkit.lp52ElementaryRoot6_intM1 _root_.OSR.Toolkit.lp52ElementaryRoot6_intF _root_.OSR.Toolkit.lp52ElementaryRoot6_cintZ _root_.OSR.Toolkit.lp52ElementaryRoot6_cintTh _root_.OSR.Toolkit.lp52ElementaryRoot6_cintT _root_.OSR.Toolkit.lp52ElementaryRoot6_cintS _root_.OSR.Toolkit.lp52ElementaryRoot6_cintO _root_.OSR.Toolkit.lp52ElementaryRoot6_cintM6 _root_.OSR.Toolkit.lp52ElementaryRoot6_cintM4 _root_.OSR.Toolkit.lp52ElementaryRoot6_cintM3 _root_.OSR.Toolkit.lp52ElementaryRoot6_cintM2 _root_.OSR.Toolkit.lp52ElementaryRoot6_cintM1 _root_.OSR.Toolkit.lp52ElementaryRoot6_cintF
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
attribute [local simp] _root_.OSR.Toolkit.lp52ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp52ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp52ElementaryWitnesses_intT _root_.OSR.Toolkit.lp52ElementaryWitnesses_intS _root_.OSR.Toolkit.lp52ElementaryWitnesses_intO _root_.OSR.Toolkit.lp52ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp52ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp52ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp52ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp52ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp52ElementaryWitnesses_intF _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintZ _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintTh _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintT _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintS _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintO _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintM6 _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintM4 _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintM3 _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintM2 _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintM1 _root_.OSR.Toolkit.lp52ElementaryWitnesses_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem r4512c78_f_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (rule78.conditions++extra) rule78.body rule78.result rule78.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ rule78.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) rule78.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := S4_1_2_1.one_defined rule78.body rule78.result rule78.integrals[0]!.2 _ valid env gs t hs
  norm_num [rule78,Defined,eval,Interp.real,recEnv] at H
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule78_counterexample_real : ¬ rule78.Holds .real := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "n" then -2 else if s = "m" then -2 else if s = "p" then 1 else 1
  intro valid
  have gs : ∀ c ∈ rule78.conditions++[],c.Holds .real env := by norm_num [rule78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  have hs : ∀ᶠ z in 𝓝 (0:ℝ),Defined .real (Function.update env "x" z) rule78.body := by
    filter_upwards with z
    norm_num [rule78,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc,Fn.sec]
  simpa [env] using r4512c78_f_necessary [] valid env gs 0 hs

end

section
attribute [local simp] _root_.OSR.Toolkit.realSourcesB_intAtP9 _root_.OSR.Toolkit.realSourcesB_intAtP8 _root_.OSR.Toolkit.realSourcesB_intAtP7 _root_.OSR.Toolkit.realSourcesB_intAtP6 _root_.OSR.Toolkit.realSourcesB_intAtP5 _root_.OSR.Toolkit.realSourcesB_intAtP4 _root_.OSR.Toolkit.realSourcesB_intAtP3 _root_.OSR.Toolkit.realSourcesB_intAtP2 _root_.OSR.Toolkit.realSourcesB_intAtP1 _root_.OSR.Toolkit.realSourcesB_intAtP0 _root_.OSR.Toolkit.realSourcesB_intAtN8 _root_.OSR.Toolkit.realSourcesB_intAtN7 _root_.OSR.Toolkit.realSourcesB_intAtN6 _root_.OSR.Toolkit.realSourcesB_intAtN5 _root_.OSR.Toolkit.realSourcesB_intAtN4 _root_.OSR.Toolkit.realSourcesB_intAtN3 _root_.OSR.Toolkit.realSourcesB_intAtN2 _root_.OSR.Toolkit.realSourcesB_intAtN1
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

noncomputable def env_rubi_4_5_1_2_r76 (s : String) : ℝ := if s = "b" then -1 else if s = "d" then -1 else if s = "e" then -(Real.pi / 6) else 0

/-- counterexample: over ℝ, at x=1 with a=0, b=-1, d=-1, e=-pi/6, f=0, other parameters 0. The source conditions hold and the integrand is defined near x=1. The result is undefined (Lean theorem OSR.SourceChecks.rubi_4_5_1_2_r76_refuted_real). -/
theorem rule77_source_counterexample_real : ¬ rule77_source.Holds .real := by
  apply Toolkit.badRec rule77_source rfl env_rubi_4_5_1_2_r76 1
  · intro i hi
    simp only [rule77_source, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · source_norm rule77_source env_rubi_4_5_1_2_r76
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source rule77_source env_rubi_4_5_1_2_r76
  · intro Φ
    source_norm rule77_source env_rubi_4_5_1_2_r76

end

section
open Calculus

def rule82 : CRule := { Toolkit.rubi4512r81 with
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_z 2)) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_z 2)))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z
    (-1))), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z 1)), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 3) (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_v "n"))
    (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_z 1))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "m")))), (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v
    "n")) (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n"))))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.integrationBounds_iv0 _root_.OSR.Toolkit.integrationBounds_iv1 _root_.OSR.Toolkit.integrationBounds_iv2 _root_.OSR.Toolkit.integrationBounds_iv3 _root_.OSR.Toolkit.integrationBounds_iv4 _root_.OSR.Toolkit.iv5 _root_.OSR.Toolkit.iv6 _root_.OSR.Toolkit.iv7 _root_.OSR.Toolkit.iv8 _root_.OSR.Toolkit.iv9 _root_.OSR.Toolkit.iv10 _root_.OSR.Toolkit.iv11 _root_.OSR.Toolkit.iv12 _root_.OSR.Toolkit.integrationBounds_ivm1 _root_.OSR.Toolkit.integrationBounds_ivm2 _root_.OSR.Toolkit.integrationBounds_ivm3 _root_.OSR.Toolkit.integrationBounds_ivm4 _root_.OSR.Toolkit.integrationBounds_ivm5 _root_.OSR.Toolkit.integrationBounds_ivm6 _root_.OSR.Toolkit.integrationBounds_ivm7 _root_.OSR.Toolkit.integrationBounds_ivm8 _root_.OSR.Toolkit.integrationBounds_ivm9 _root_.OSR.Toolkit.integrationBounds_ivm10 _root_.OSR.Toolkit.integrationBounds_ivm11 _root_.OSR.Toolkit.integrationBounds_ivm12 _root_.OSR.Toolkit.integrationBounds_ivnat _root_.OSR.Toolkit.integrationBounds_ivneg
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule82_counterexample_real : ¬ rule82.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule82.conditions rule82.body rule82.result rule82.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" then ((1 : ℝ) / 2) else if s = "f" then (-1 : ℝ) else if s = "n" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
    obtain ⟨h1, h2⟩ := hw
    try simp [rule82, Toolkit.rubi4512r81, Defined, eval, Interp.real]
    repeat' constructor
    all_goals first | positivity | linarith | nlinarith [h1, h2] | exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])).ne' | norm_num)
    (fun h w => w * (((rule82.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then ((1 : ℝ) / 2) else if s = "f" then (-1 : ℝ) else if s = "n" then (2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule82, Toolkit.rubi4512r81, Cond.Holds, Defined, eval, Interp.real] <;> norm_num <;> positivity
  · simp only [rule82, Toolkit.rubi4512r81, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule82, Toolkit.rubi4512r81, Defined, eval, Interp.real, recEnv] at h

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

/-- 4.5.1.2 #79 fails over `ℝ` at `f = 0`, `b = 3`, `n = 5`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule80_fractional_counterexample_real : ¬rule80.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule80 h (by simp [rule80, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 3 else if s = "n" then 5 else 1)
    (by real_defined [rule80])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule80, h0, h0.ne', pow_pos h0 2])
  real_defined [rule80] at hΦ

end

section
open OSR OSR.Calculus

/-- `rubi4512r79` with the conditions `b ≠ 0`, `f ≠ 0` and `m + n - 1 ≠ 0`. -/
def rule80_nondegenerate : CRule :=
  { rule80 with
    id := rule80.id ++ "_nondegenerate"
    conditions := rule80.conditions ++ [.ne (.var "b") (.int 0), .ne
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
  refine (((((((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_cot_d fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hd2.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_csc_d fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hd1.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_csc_d fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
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
  simp only [Toolkit.section4_5StatedMore_noInt_3_2 I, false_or] at *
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

theorem half_complex (k : ℤ) (h : (2 : ℂ)⁻¹ = k) : False :=
  Toolkit.section4_5_1_half_real k (by have := congrArg Complex.re h; simpa using this)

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
  refine ((((Toolkit.section4_5_1_hasDerivAt_cos trig e f t).mul (K.hasDerivAt_comp'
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
  r4512c78Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_5.section4_5_1_real_cotd S4_5.section4_5_1_real_cscr Toolkit.section4_5_1_real_cscd
    real_root S4_5_1.real_ord S4_5.real_csc Toolkit.section4_5_1_real_trig Toolkit.section4_5_1_real_tri Toolkit.section4_5_1_real_cot

theorem rule78_nondegenerate_fractional_complex : rule78_nondegenerate.HoldsF .complex :=
  r4512c78Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_5.section4_5_1_complex_cotd S4_5.section4_5_1_complex_cscr
    Toolkit.section4_5_1_complex_cscd complex_root S4_5_1.complex_ord S4_5.complex_csc Toolkit.section4_5_1_complex_trig Toolkit.section4_5_1_complex_tri Toolkit.section4_5_1_complex_cot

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
  · exact Toolkit.section4_5_1_half_real k hk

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
  · exact half_complex k hk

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

/-- 4.5.1.2 #78 fails over `ℝ` at `f = 0`, `a = 5 / 2`, `n = -7 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule79_fractional_counterexample_real : ¬rule79.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined rule79 h
    (by simp [rule79, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 5 / 2 else if s = "n" then -7 / 2 else 1)
    (by real_defined [rule79, Toolkit.section4_7StatedCounterexamplesMore_halves, Toolkit.section4_7StatedCounterexamplesMore_rats, Toolkit.thirds, Toolkit.defs_more, Toolkit.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule79, h0, h0.ne', pow_pos h0 2, Toolkit.section4_7StatedCounterexamplesMore_halves, Toolkit.section4_7StatedCounterexamplesMore_rats,
        Toolkit.thirds, Toolkit.defs_more, Toolkit.more_vals])
  real_defined [rule79, substAtF, List.lookup, Toolkit.root_one, Toolkit.section4_7StatedCounterexamplesMore_halves, Toolkit.section4_7StatedCounterexamplesMore_rats,
    Toolkit.thirds, Toolkit.defs_more, Toolkit.more_vals] at hΦ

end

end OSR.Rubi.S4_5_1_2
