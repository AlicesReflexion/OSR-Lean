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
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4_3.Lemmas
public import OSR.Rubi.C4.S4_3_10.Stated
public import OSR.Rubi.C4.S4_3_11.Stated
public import OSR.Rubi.C4.S4_3_1_1.Stated
public import OSR.Rubi.C4.S4_3_1_2.Stated
public import OSR.Rubi.C4.S4_3_2_1.Lemmas
public import OSR.Rubi.C4.S4_3_2_1.Stated
public import OSR.Rubi.C4.S4_3_2_3.Stated
public import OSR.Rubi.C4.S4_3_3_1.Stated
public import OSR.Rubi.C4.S4_3_4_1.Stated
public import OSR.Rubi.C4.S4_3_4_2.Stated
public import OSR.Rubi.C4.S4_3_9.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.Lp49ElementaryReal
public import OSR.Toolkit.LocalSimp.Lp49ElementaryTangent
public import OSR.Toolkit.LocalSimp.Lp50ElementaryRepairs
public import OSR.Toolkit.LocalSimp.Lp50ElementaryTan1
public import OSR.Toolkit.LocalSimp.Lp50ElementaryTan2
public import OSR.Toolkit.LocalSimp.Lp50ElementaryTan3
public import OSR.Toolkit.LocalSimp.Lp50ElementaryWitnesses
public import OSR.Toolkit.Lp37RealIsotropic
public import OSR.Toolkit.Lp49ElementaryReal
public import OSR.Toolkit.Lp50ElementaryWitnesses
public import OSR.Toolkit.Lp54TangentDomains
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4_3
public import OSR.Toolkit.Section4_5StatedMore

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_2_1

section
open OSR OSR.Calculus Filter Topology

/-- The real sum-of-squares guard forces both coefficients to vanish. -/
theorem rule44_source_real : rule44_source.Holds .real := by
  intro env guards t dom
  have g := guards _ (show rule44_source.conditions[1]! ∈ rule44_source.conditions by simp [rule44_source])
  norm_num [rule44_source, Cond.Holds, Defined, eval, Interp.real, Toolkit.lp37RealIsotropic_readTwo] at g
  obtain ⟨ha,hb⟩ := Toolkit.zeroPair g
  have det := guards _ (show rule44_source.conditions[0]! ∈ rule44_source.conditions by simp [rule44_source])
  simp [rule44_source, Cond.Holds, Defined, eval, Interp.real, ha, hb] at det

end

section
attribute [local simp] _root_.OSR.Toolkit.lp49ElementaryReal_intZ _root_.OSR.Toolkit.lp49ElementaryReal_intTh _root_.OSR.Toolkit.lp49ElementaryReal_intT _root_.OSR.Toolkit.lp49ElementaryReal_intS _root_.OSR.Toolkit.lp49ElementaryReal_intO _root_.OSR.Toolkit.lp49ElementaryReal_intM6 _root_.OSR.Toolkit.lp49ElementaryReal_intM4 _root_.OSR.Toolkit.lp49ElementaryReal_intM3 _root_.OSR.Toolkit.lp49ElementaryReal_intM2 _root_.OSR.Toolkit.lp49ElementaryReal_intM1 _root_.OSR.Toolkit.lp49ElementaryReal_intF _root_.OSR.Toolkit.lp49ElementaryReal_cintZ _root_.OSR.Toolkit.lp49ElementaryReal_cintTh _root_.OSR.Toolkit.lp49ElementaryReal_cintT _root_.OSR.Toolkit.lp49ElementaryReal_cintS _root_.OSR.Toolkit.lp49ElementaryReal_cintO _root_.OSR.Toolkit.lp49ElementaryReal_cintM6 _root_.OSR.Toolkit.lp49ElementaryReal_cintM4 _root_.OSR.Toolkit.lp49ElementaryReal_cintM3 _root_.OSR.Toolkit.lp49ElementaryReal_cintM2 _root_.OSR.Toolkit.lp49ElementaryReal_cintM1 _root_.OSR.Toolkit.lp49ElementaryReal_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem r4321c43_real_empty (env : String → ℝ) (gs : ∀ c ∈ rule43.conditions,c.Holds .real env) : False := by
  have g0 := gs _ (show rule43.conditions[0]! ∈ rule43.conditions by simp [rule43,S4_3_3_1.rule13])
  norm_num [rule43,S4_3_3_1.rule13,Cond.Holds,Defined,eval,Interp.real,Toolkit.crossSum] at g0
  have g1 := gs _ (show rule43.conditions[1]! ∈ rule43.conditions by simp [rule43,S4_3_3_1.rule13])
  norm_num [rule43,S4_3_3_1.rule13,Cond.Holds,Defined,eval,Interp.real,Toolkit.crossSum] at g1
  have ha : env "a"=0 := by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
  have hb : env "b"=0 := by nlinarith [sq_nonneg (env "a"),sq_nonneg (env "b")]
  simp [ha,hb] at g0

theorem rule43_real : rule43.Holds .real := by
  intro env gs;exact (r4321c43_real_empty env gs).elim

end

section
attribute [local simp] _root_.OSR.Toolkit.lp49ElementaryTangent_intZ _root_.OSR.Toolkit.lp49ElementaryTangent_intTh _root_.OSR.Toolkit.lp49ElementaryTangent_intT _root_.OSR.Toolkit.lp49ElementaryTangent_intS _root_.OSR.Toolkit.lp49ElementaryTangent_intO _root_.OSR.Toolkit.lp49ElementaryTangent_intM6 _root_.OSR.Toolkit.lp49ElementaryTangent_intM4 _root_.OSR.Toolkit.lp49ElementaryTangent_intM3 _root_.OSR.Toolkit.lp49ElementaryTangent_intM2 _root_.OSR.Toolkit.lp49ElementaryTangent_intM1 _root_.OSR.Toolkit.lp49ElementaryTangent_intF _root_.OSR.Toolkit.lp49ElementaryTangent_cintZ _root_.OSR.Toolkit.lp49ElementaryTangent_cintTh _root_.OSR.Toolkit.lp49ElementaryTangent_cintT _root_.OSR.Toolkit.lp49ElementaryTangent_cintS _root_.OSR.Toolkit.lp49ElementaryTangent_cintO _root_.OSR.Toolkit.lp49ElementaryTangent_cintM6 _root_.OSR.Toolkit.lp49ElementaryTangent_cintM4 _root_.OSR.Toolkit.lp49ElementaryTangent_cintM3 _root_.OSR.Toolkit.lp49ElementaryTangent_cintM2 _root_.OSR.Toolkit.lp49ElementaryTangent_cintM1 _root_.OSR.Toolkit.lp49ElementaryTangent_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rule43_complex : rule43.Holds .complex := by
  intro env gs t source
  have g0 := gs _ (show rule43.conditions[0]! ∈ rule43.conditions by simp [rule43,S4_3_3_1.rule13])
  norm_num [rule43,S4_3_3_1.rule13,Toolkit.crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g0
  have g1 := gs _ (show rule43.conditions[1]! ∈ rule43.conditions by simp [rule43,S4_3_3_1.rule13])
  norm_num [rule43,S4_3_3_1.rule13,Toolkit.crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g1
  have g2 := gs _ (show rule43.conditions[2]! ∈ rule43.conditions by simp [rule43,S4_3_3_1.rule13])
  norm_num [rule43,S4_3_3_1.rule13,Toolkit.crossSum,Defined,eval,Interp.complex,recEnv,Cond.Holds] at g2
  have nz : env "a"*env "c"+-(env "b"*env "d") ≠ 0 := by
    intro h
    apply g2
    have hb : env "b" ≠ 0 := by
      intro q
      rw [q] at g1
      have ha : env "a"=0 := by simpa using g1
      simp [ha,q] at g0
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hb)
    linear_combination (env "c")^2*g1 - (env "a"*env "c"+env "b"*env "d")*h
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rule43,S4_3_3_1.rule13,Toolkit.crossSum,Defined,eval,Interp.complex,recEnv,hm] at H
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule43,S4_3_3_1.rule13,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;> norm_num [rule43,S4_3_3_1.rule13,Toolkit.crossSum,Defined,eval,Interp.complex,recEnv,hm] at hv ⊢ <;> tauto
  · filter_upwards with v
    norm_num [rule43,S4_3_3_1.rule13,Toolkit.crossSum,Defined,eval,Interp.complex,recEnv,hm]
    exact nz
  · have s1 := slopes _ (show rule43.integrals[0]! ∈ rule43.integrals by simp [rule43,S4_3_3_1.rule13])
    have s2 := slopes _ (show rule43.integrals[1]! ∈ rule43.integrals by simp [rule43,S4_3_3_1.rule13])
    norm_num [rule43,S4_3_3_1.rule13,Toolkit.crossSum,Defined,eval,Interp.complex,recEnv,hm,-mul_inv_rev] at s1 s2 ⊢
    have d := (s1.const_mul ((env "a")*(env "a"*env "c"+-(env "b"*env "d"))⁻¹)).add ((s2.const_mul ((env "d")*(env "a"*env "c"+-(env "b"*env "d"))⁻¹)).neg)
    convert d using 1
    all_goals
      have h := source.self_of_nhds
      norm_num [rule43,S4_3_3_1.rule13,Toolkit.crossSum,Defined,eval,Interp.complex,recEnv,hm] at h
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.lp50ElementaryRepairs_intZ _root_.OSR.Toolkit.lp50ElementaryRepairs_intTh _root_.OSR.Toolkit.lp50ElementaryRepairs_intT _root_.OSR.Toolkit.lp50ElementaryRepairs_intS _root_.OSR.Toolkit.lp50ElementaryRepairs_intO _root_.OSR.Toolkit.lp50ElementaryRepairs_intM6 _root_.OSR.Toolkit.lp50ElementaryRepairs_intM4 _root_.OSR.Toolkit.lp50ElementaryRepairs_intM3 _root_.OSR.Toolkit.lp50ElementaryRepairs_intM2 _root_.OSR.Toolkit.lp50ElementaryRepairs_intM1 _root_.OSR.Toolkit.lp50ElementaryRepairs_intF _root_.OSR.Toolkit.lp50ElementaryRepairs_cintZ _root_.OSR.Toolkit.lp50ElementaryRepairs_cintTh _root_.OSR.Toolkit.lp50ElementaryRepairs_cintT _root_.OSR.Toolkit.lp50ElementaryRepairs_cintS _root_.OSR.Toolkit.lp50ElementaryRepairs_cintO _root_.OSR.Toolkit.lp50ElementaryRepairs_cintM6 _root_.OSR.Toolkit.lp50ElementaryRepairs_cintM4 _root_.OSR.Toolkit.lp50ElementaryRepairs_cintM3 _root_.OSR.Toolkit.lp50ElementaryRepairs_cintM2 _root_.OSR.Toolkit.lp50ElementaryRepairs_cintM1 _root_.OSR.Toolkit.lp50ElementaryRepairs_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rule46_nondegenerate : CRule := { rule46 with id := rule46.id ++ "_nondegenerate",conditions := rule46.conditions ++ [(.ne (.var "d") (.int 0)), (.ne (.var "f") (.int 0))] }

def rule49_nondegenerate : CRule := { rule49 with id := rule49.id ++ "_nondegenerate",conditions := rule49.conditions ++ [(.ne (.var "f") (.int 0))] }

def rule51_nondegenerate : CRule := { rule51 with id := rule51.id ++ "_nondegenerate",conditions := rule51.conditions ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp50ElementaryTan1_intZ _root_.OSR.Toolkit.lp50ElementaryTan1_intTh _root_.OSR.Toolkit.lp50ElementaryTan1_intT _root_.OSR.Toolkit.lp50ElementaryTan1_intS _root_.OSR.Toolkit.lp50ElementaryTan1_intO _root_.OSR.Toolkit.lp50ElementaryTan1_intM6 _root_.OSR.Toolkit.lp50ElementaryTan1_intM4 _root_.OSR.Toolkit.lp50ElementaryTan1_intM3 _root_.OSR.Toolkit.lp50ElementaryTan1_intM2 _root_.OSR.Toolkit.lp50ElementaryTan1_intM1 _root_.OSR.Toolkit.lp50ElementaryTan1_intF _root_.OSR.Toolkit.lp50ElementaryTan1_cintZ _root_.OSR.Toolkit.lp50ElementaryTan1_cintTh _root_.OSR.Toolkit.lp50ElementaryTan1_cintT _root_.OSR.Toolkit.lp50ElementaryTan1_cintS _root_.OSR.Toolkit.lp50ElementaryTan1_cintO _root_.OSR.Toolkit.lp50ElementaryTan1_cintM6 _root_.OSR.Toolkit.lp50ElementaryTan1_cintM4 _root_.OSR.Toolkit.lp50ElementaryTan1_cintM3 _root_.OSR.Toolkit.lp50ElementaryTan1_cintM2 _root_.OSR.Toolkit.lp50ElementaryTan1_cintM1 _root_.OSR.Toolkit.lp50ElementaryTan1_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem rule46_nondegenerate_real : rule46_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rule46,rule46_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at H
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rule46,rule46_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at H
  have en := (intValue?_eq _ _).1 hn
  have ixm1 : intValue? (env "m"+(-3:ℝ))=some (m+(-3)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have ixm2 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have ixm3 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have ixn5 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rule46.conditions[0]! ∈ rule46_nondegenerate.conditions by simp [rule46_nondegenerate,rule46])
  norm_num [rule46,rule46_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm1,ixm2,ixm3,ixn5,Cond.Holds] at g0
  have g1 := gs _ (show rule46.conditions[1]! ∈ rule46_nondegenerate.conditions by simp [rule46_nondegenerate,rule46])
  norm_num [rule46,rule46_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm1,ixm2,ixm3,ixn5,Cond.Holds] at g1
  have g2 := gs _ (show rule46.conditions[2]! ∈ rule46_nondegenerate.conditions by simp [rule46_nondegenerate,rule46])
  norm_num [rule46,rule46_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm1,ixm2,ixm3,ixn5,Cond.Holds] at g2
  have g3 := gs _ (show rule46.conditions[3]! ∈ rule46_nondegenerate.conditions by simp [rule46_nondegenerate,rule46])
  norm_num [rule46,rule46_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm1,ixm2,ixm3,ixn5,Cond.Holds] at g3
  have boundm : 2 < m := by rw [em] at g3;exact_mod_cast g3
  have g4 := gs _ (show rule46.conditions[4]! ∈ rule46_nondegenerate.conditions by simp [rule46_nondegenerate,rule46])
  norm_num [rule46,rule46_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm1,ixm2,ixm3,ixn5,Cond.Holds] at g4
  have boundn : n < -1 := by rw [en] at g4;exact_mod_cast g4
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rule46_nondegenerate.conditions by simp [rule46_nondegenerate,rule46])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hd
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule46_nondegenerate.conditions by simp [rule46_nondegenerate,rule46])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hz : env "n"+1 ≠ 0 := by linarith
  have H := source.self_of_nhds
  norm_num [rule46,rule46_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm1,ixm2,ixm3,ixn5] at H
  have hc : Real.cos (env "e"+env "f"*t) ≠ 0 := by tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule46,rule46_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [rule46,rule46_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm1,ixm2,ixm3,ixn5] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [rule46,rule46_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm1,ixm2,ixm3,ixn5] at hv ⊢
    grind
  · have slope := slopes _ (show rule46.integrals[0]! ∈ rule46_nondegenerate.integrals by simp [rule46,rule46_nondegenerate])
    norm_num [rule46,rule46_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm1,ixm2,ixm3,ixn5,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have binm := (tanD.const_mul (env "b")).const_add (env "a")
    have powm := OSR.Lp41ShiftedPower.next_deriv binm (m+(-3)) (fun h => by dsimp; grind)
    rw [show (m+(-3))+1=(m+(-2)) by omega] at powm
    have binn := (tanD.const_mul (env "d")).const_add (env "c")
    have pown := OSR.Lp41ShiftedPower.next_deriv binn n (fun h => by dsimp; grind)
    rw [show n+1=(n+(1)) by omega] at pown
    have D := (((powm.const_mul (((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))^2))).mul pown).mul_const (((env "d")*(env "f")*((env "n")+(1:ℝ))*(((env "c")^2)+((env "d")^2)))⁻¹)).add ((slope.const_mul ((1:ℝ)*(((env "d")*((env "n")+(1:ℝ))*(((env "c")^2)+((env "d")^2)))⁻¹))).neg)
    convert D using 1
    · funext z; dsimp [Function.comp]; ring
    ·
      have stm1 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-3)) (fun h => by grind)
      rw [show (m+(-3))+1=(m+(-2)) by omega] at stm1
      have stm2 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-2)) (fun h => by grind)
      rw [show (m+(-2))+1=(m+(-1)) by omega] at stm2
      have stm3 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-1)) (fun h => by grind)
      rw [show (m+(-1))+1=m by omega] at stm3
      simp only [stm3,stm2,stm1]
      generalize (env "a"+env "b"*(Real.tan (env "e"+env "f"*t)))^(m+(-3)) = Vm
      have stn4 := OSR.Lp41ShiftedPower.next (env "c"+env "d"*(Real.tan (env "e"+env "f"*t))) n (fun h => by grind)
      simp only [stn4]
      generalize (env "c"+env "d"*(Real.tan (env "e"+env "f"*t)))^n = Vn
      simp only [Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      rw [←em,←en]
      field_simp [*]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.lp50ElementaryTan2_intZ _root_.OSR.Toolkit.lp50ElementaryTan2_intTh _root_.OSR.Toolkit.lp50ElementaryTan2_intT _root_.OSR.Toolkit.lp50ElementaryTan2_intS _root_.OSR.Toolkit.lp50ElementaryTan2_intO _root_.OSR.Toolkit.lp50ElementaryTan2_intM6 _root_.OSR.Toolkit.lp50ElementaryTan2_intM4 _root_.OSR.Toolkit.lp50ElementaryTan2_intM3 _root_.OSR.Toolkit.lp50ElementaryTan2_intM2 _root_.OSR.Toolkit.lp50ElementaryTan2_intM1 _root_.OSR.Toolkit.lp50ElementaryTan2_intF _root_.OSR.Toolkit.lp50ElementaryTan2_cintZ _root_.OSR.Toolkit.lp50ElementaryTan2_cintTh _root_.OSR.Toolkit.lp50ElementaryTan2_cintT _root_.OSR.Toolkit.lp50ElementaryTan2_cintS _root_.OSR.Toolkit.lp50ElementaryTan2_cintO _root_.OSR.Toolkit.lp50ElementaryTan2_cintM6 _root_.OSR.Toolkit.lp50ElementaryTan2_cintM4 _root_.OSR.Toolkit.lp50ElementaryTan2_cintM3 _root_.OSR.Toolkit.lp50ElementaryTan2_cintM2 _root_.OSR.Toolkit.lp50ElementaryTan2_cintM1 _root_.OSR.Toolkit.lp50ElementaryTan2_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem rule49_nondegenerate_real : rule49_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rule49,rule49_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at H
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rule49,rule49_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at H
  have en := (intValue?_eq _ _).1 hn
  have ixm5 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have ixn3 : intValue? (env "n"+(-1:ℝ))=some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rule49.conditions[0]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate,rule49])
  norm_num [rule49,rule49_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm5,ixn3,Cond.Holds] at g0
  have g1 := gs _ (show rule49.conditions[1]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate,rule49])
  norm_num [rule49,rule49_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm5,ixn3,Cond.Holds] at g1
  have g2 := gs _ (show rule49.conditions[2]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate,rule49])
  norm_num [rule49,rule49_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm5,ixn3,Cond.Holds] at g2
  have g3 := gs _ (show rule49.conditions[3]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate,rule49])
  norm_num [rule49,rule49_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm5,ixn3,Cond.Holds] at g3
  have boundm : m < -1 := by rw [em] at g3;exact_mod_cast g3
  have g4 := gs _ (show rule49.conditions[4]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate,rule49])
  norm_num [rule49,rule49_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm5,ixn3,Cond.Holds] at g4
  have boundn : 0 < n := by rw [en] at g4;exact_mod_cast g4
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate,rule49])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hz : env "m"+1 ≠ 0 := by linarith
  have H := source.self_of_nhds
  norm_num [rule49,rule49_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm5,ixn3] at H
  have hc : Real.cos (env "e"+env "f"*t) ≠ 0 := by tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule49,rule49_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [rule49,rule49_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm5,ixn3] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [rule49,rule49_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm5,ixn3] at hv ⊢
    grind
  · have slope := slopes _ (show rule49.integrals[0]! ∈ rule49_nondegenerate.integrals by simp [rule49,rule49_nondegenerate])
    norm_num [rule49,rule49_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm5,ixn3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have binm := (tanD.const_mul (env "b")).const_add (env "a")
    have powm := OSR.Lp41ShiftedPower.next_deriv binm m (fun h => by dsimp; grind)
    rw [show m+1=(m+(1)) by omega] at powm
    have binn := (tanD.const_mul (env "d")).const_add (env "c")
    have pown := OSR.Lp41ShiftedPower.next_deriv binn (n+(-1)) (fun h => by dsimp; grind)
    rw [show (n+(-1))+1=n by omega] at pown
    have D := (((powm.const_mul ((env "b"))).mul pown).mul_const (((env "f")*((env "m")+(1:ℝ))*(((env "a")^2)+((env "b")^2)))⁻¹)).add ((slope.const_mul ((1:ℝ)*((((env "m")+(1:ℝ))*(((env "a")^2)+((env "b")^2)))⁻¹))))
    convert D using 1
    · funext z; dsimp [Function.comp]; ring
    ·
      have stm4 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) m (fun h => by grind)
      simp only [stm4]
      generalize (env "a"+env "b"*(Real.tan (env "e"+env "f"*t)))^m = Vm
      have stn3 := OSR.Lp41ShiftedPower.next (env "c"+env "d"*(Real.tan (env "e"+env "f"*t))) (n+(-1)) (fun h => by grind)
      rw [show (n+(-1))+1=n by omega] at stn3
      simp only [stn3]
      generalize (env "c"+env "d"*(Real.tan (env "e"+env "f"*t)))^(n+(-1)) = Vn
      simp only [Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      rw [←em,←en]
      field_simp [*]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.lp50ElementaryTan3_intZ _root_.OSR.Toolkit.lp50ElementaryTan3_intTh _root_.OSR.Toolkit.lp50ElementaryTan3_intT _root_.OSR.Toolkit.lp50ElementaryTan3_intS _root_.OSR.Toolkit.lp50ElementaryTan3_intO _root_.OSR.Toolkit.lp50ElementaryTan3_intM6 _root_.OSR.Toolkit.lp50ElementaryTan3_intM4 _root_.OSR.Toolkit.lp50ElementaryTan3_intM3 _root_.OSR.Toolkit.lp50ElementaryTan3_intM2 _root_.OSR.Toolkit.lp50ElementaryTan3_intM1 _root_.OSR.Toolkit.lp50ElementaryTan3_intF _root_.OSR.Toolkit.lp50ElementaryTan3_cintZ _root_.OSR.Toolkit.lp50ElementaryTan3_cintTh _root_.OSR.Toolkit.lp50ElementaryTan3_cintT _root_.OSR.Toolkit.lp50ElementaryTan3_cintS _root_.OSR.Toolkit.lp50ElementaryTan3_cintO _root_.OSR.Toolkit.lp50ElementaryTan3_cintM6 _root_.OSR.Toolkit.lp50ElementaryTan3_cintM4 _root_.OSR.Toolkit.lp50ElementaryTan3_cintM3 _root_.OSR.Toolkit.lp50ElementaryTan3_cintM2 _root_.OSR.Toolkit.lp50ElementaryTan3_cintM1 _root_.OSR.Toolkit.lp50ElementaryTan3_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem rule51_nondegenerate_real : rule51_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rule51,rule51_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at H
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rule51,rule51_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at H
  have en := (intValue?_eq _ _).1 hn
  have ixm2 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have ixm3 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em];push_cast;ring)
  have ixn3 : intValue? (env "n"+(-1:ℝ))=some (n+(-1)) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rule51.conditions[0]! ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate,rule51])
  norm_num [rule51,rule51_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm2,ixm3,ixn3,Cond.Holds] at g0
  have g1 := gs _ (show rule51.conditions[1]! ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate,rule51])
  norm_num [rule51,rule51_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm2,ixm3,ixn3,Cond.Holds] at g1
  have g2 := gs _ (show rule51.conditions[2]! ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate,rule51])
  norm_num [rule51,rule51_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm2,ixm3,ixn3,Cond.Holds] at g2
  have g3 := gs _ (show rule51.conditions[3]! ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate,rule51])
  norm_num [rule51,rule51_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm2,ixm3,ixn3,Cond.Holds] at g3
  have boundm : 1 < m := by rw [em] at g3;exact_mod_cast g3
  have g4 := gs _ (show rule51.conditions[4]! ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate,rule51])
  norm_num [rule51,rule51_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm2,ixm3,ixn3,Cond.Holds] at g4
  have boundn : 0 < n := by rw [en] at g4;exact_mod_cast g4
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate,rule51])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hz : env "m"+env "n"+(-1) ≠ 0 := by linarith
  have H := source.self_of_nhds
  norm_num [rule51,rule51_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm2,ixm3,ixn3] at H
  have hc : Real.cos (env "e"+env "f"*t) ≠ 0 := by tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule51,rule51_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [rule51,rule51_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm2,ixm3,ixn3] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [rule51,rule51_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm2,ixm3,ixn3] at hv ⊢
    grind
  · have slope := slopes _ (show rule51.integrals[0]! ∈ rule51_nondegenerate.integrals by simp [rule51,rule51_nondegenerate])
    norm_num [rule51,rule51_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,ixm2,ixm3,ixn3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have binm := (tanD.const_mul (env "b")).const_add (env "a")
    have powm := OSR.Lp41ShiftedPower.next_deriv binm (m+(-2)) (fun h => by dsimp; grind)
    rw [show (m+(-2))+1=(m+(-1)) by omega] at powm
    have binn := (tanD.const_mul (env "d")).const_add (env "c")
    have pown := OSR.Lp41ShiftedPower.next_deriv binn (n+(-1)) (fun h => by dsimp; grind)
    rw [show (n+(-1))+1=n by omega] at pown
    have D := (((powm.const_mul ((env "b"))).mul pown).mul_const (((env "f")*((env "m")+(env "n")+((-1:ℝ)*(1:ℝ))))⁻¹)).add ((slope.const_mul ((1:ℝ)*(((env "m")+(env "n")+((-1:ℝ)*(1:ℝ)))⁻¹))))
    convert D using 1
    · funext z; dsimp [Function.comp]; ring
    ·
      have stm2 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-2)) (fun h => by grind)
      rw [show (m+(-2))+1=(m+(-1)) by omega] at stm2
      have stm3 := OSR.Lp41ShiftedPower.next (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-1)) (fun h => by grind)
      rw [show (m+(-1))+1=m by omega] at stm3
      simp only [stm3,stm2]
      generalize (env "a"+env "b"*(Real.tan (env "e"+env "f"*t)))^(m+(-2)) = Vm
      have stn3 := OSR.Lp41ShiftedPower.next (env "c"+env "d"*(Real.tan (env "e"+env "f"*t))) (n+(-1)) (fun h => by grind)
      rw [show (n+(-1))+1=n by omega] at stn3
      simp only [stn3]
      generalize (env "c"+env "d"*(Real.tan (env "e"+env "f"*t)))^(n+(-1)) = Vn
      simp only [Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      rw [←em,←en]
      field_simp [*]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.lp50ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp50ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp50ElementaryWitnesses_intT _root_.OSR.Toolkit.lp50ElementaryWitnesses_intS _root_.OSR.Toolkit.lp50ElementaryWitnesses_intO _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp50ElementaryWitnesses_intF _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintZ _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintTh _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintT _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintS _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintO _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM6 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM4 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM3 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM2 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintM1 _root_.OSR.Toolkit.lp50ElementaryWitnesses_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem r4321c46_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule46.conditions ++ extra) rule46.body rule46.result rule46.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule46.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule46.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.lp50ElementaryWitnesses_one_defined rule46.body rule46.result rule46.integrals[0]!.2 _ valid env gs t hs
  norm_num [rule46,Defined,eval,Interp.real,recEnv] at H
  tauto

theorem r4321c46_d_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule46.conditions ++ extra) rule46.body rule46.result rule46.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule46.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule46.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.lp50ElementaryWitnesses_one_defined rule46.body rule46.result rule46.integrals[0]!.2 _ valid env gs t hs
  norm_num [rule46,Defined,eval,Interp.real,recEnv] at H
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule46_counterexample_real : ¬ rule46.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 3 else if s = "n" then -2 else 1
  intro H
  have gs : ∀ c ∈ rule46.conditions ++ [],c.Holds .real env := by norm_num [rule46,env,Cond.Holds,Defined,eval,Interp.real]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule46.body := by
    filter_upwards with v
    norm_num [rule46,env,Defined,eval,Interp.real]
  simpa [env] using r4321c46_f_necessary [] H env gs 0 src

theorem r4321c49_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule49.conditions ++ extra) rule49.body rule49.result rule49.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule49.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule49.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.lp50ElementaryWitnesses_one_defined rule49.body rule49.result rule49.integrals[0]!.2 _ valid env gs t hs
  norm_num [rule49,Defined,eval,Interp.real,recEnv] at H
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule49_counterexample_real : ¬ rule49.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then -2 else if s = "n" then 1 else 1
  intro H
  have gs : ∀ c ∈ rule49.conditions ++ [],c.Holds .real env := by norm_num [rule49,env,Cond.Holds,Defined,eval,Interp.real]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule49.body := by
    filter_upwards with v
    norm_num [rule49,env,Defined,eval,Interp.real]
  simpa [env] using r4321c49_f_necessary [] H env gs 0 src

theorem r4321c51_f_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule51.conditions ++ extra) rule51.body rule51.result rule51.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule51.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule51.body) : env "f" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.lp50ElementaryWitnesses_one_defined rule51.body rule51.result rule51.integrals[0]!.2 _ valid env gs t hs
  norm_num [rule51,Defined,eval,Interp.real,recEnv] at H
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule51_counterexample_real : ¬ rule51.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "c" then 2 else if s = "m" then 2 else if s = "n" then 1 else 1
  intro H
  have gs : ∀ c ∈ rule51.conditions ++ [],c.Holds .real env := by norm_num [rule51,env,Cond.Holds,Defined,eval,Interp.real]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule51.body := by
    filter_upwards with v
    norm_num [rule51,env,Defined,eval,Interp.real]
  simpa [env] using r4321c51_f_necessary [] H env gs 0 src

theorem r4331c18_d_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (S4_3_3_1.rule18.conditions ++ extra) S4_3_3_1.rule18.body S4_3_3_1.rule18.result S4_3_3_1.rule18.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ S4_3_3_1.rule18.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) S4_3_3_1.rule18.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.lp50ElementaryWitnesses_one_defined S4_3_3_1.rule18.body S4_3_3_1.rule18.result S4_3_3_1.rule18.integrals[0]!.2 _ valid env gs t hs
  norm_num [S4_3_3_1.rule18,Defined,eval,Interp.real,recEnv] at H
  tauto

theorem r4342c5_d_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (S4_3_4_2.rule5.conditions ++ extra) S4_3_4_2.rule5.body S4_3_4_2.rule5.result S4_3_4_2.rule5.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ S4_3_4_2.rule5.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) S4_3_4_2.rule5.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.lp50ElementaryWitnesses_one_defined S4_3_4_2.rule5.body S4_3_4_2.rule5.result S4_3_4_2.rule5.integrals[0]!.2 _ valid env gs t hs
  norm_num [S4_3_4_2.rule5,Defined,eval,Interp.real,recEnv] at H
  tauto

end

section
open OSR OSR.Calculus

theorem r28_empty (env : String → ℝ) (gs : ∀ g∈rule28.conditions, g.Holds .real env) : False :=
  Toolkit.impossible env (gs rule28.conditions[0] (by exact List.getElem_mem ..))
    (gs rule28.conditions[1] (by exact List.getElem_mem ..))

theorem rule28_real : rule28.Holds .real := by
  intro env gs
  exact (r28_empty env gs).elim

theorem r29_empty (env : String → ℝ) (gs : ∀ g∈rule29.conditions, g.Holds .real env) : False :=
  Toolkit.impossible env (gs rule29.conditions[0] (by exact List.getElem_mem ..))
    (gs rule29.conditions[1] (by exact List.getElem_mem ..))

theorem rule29_real : rule29.Holds .real := by
  intro env gs
  exact (r29_empty env gs).elim

theorem r30_empty (env : String → ℝ) (gs : ∀ g∈rule30.conditions, g.Holds .real env) : False :=
  Toolkit.impossible env (gs rule30.conditions[0] (by exact List.getElem_mem ..))
    (gs rule30.conditions[1] (by exact List.getElem_mem ..))

theorem rule30_real : rule30.Holds .real := by
  intro env gs
  exact (r30_empty env gs).elim

theorem r31_empty (env : String → ℝ) (gs : ∀ g∈rule31.conditions, g.Holds .real env) : False :=
  Toolkit.impossible env (gs rule31.conditions[0] (by exact List.getElem_mem ..))
    (gs rule31.conditions[1] (by exact List.getElem_mem ..))

theorem rule31_real : rule31.Holds .real := by
  intro env gs
  exact (r31_empty env gs).elim

theorem r33_empty (env : String → ℝ) (gs : ∀ g∈rule33.conditions, g.Holds .real env) : False :=
  Toolkit.impossible env (gs rule33.conditions[0] (by exact List.getElem_mem ..))
    (gs rule33.conditions[1] (by exact List.getElem_mem ..))

theorem rule33_real : rule33.Holds .real := by
  intro env gs
  exact (r33_empty env gs).elim

theorem r34_empty (env : String → ℝ) (gs : ∀ g∈rule34.conditions, g.Holds .real env) : False :=
  Toolkit.impossible env (gs rule34.conditions[0] (by exact List.getElem_mem ..))
    (gs rule34.conditions[1] (by exact List.getElem_mem ..))

theorem rule34_real : rule34.Holds .real := by
  intro env gs
  exact (r34_empty env gs).elim

theorem r37_empty (env : String → ℝ) (gs : ∀ g∈rule37.conditions, g.Holds .real env) : False :=
  Toolkit.impossible env (gs rule37.conditions[0] (by exact List.getElem_mem ..))
    (gs rule37.conditions[1] (by exact List.getElem_mem ..))

theorem rule37_real : rule37.Holds .real := by
  intro env gs
  exact (r37_empty env gs).elim

theorem r38_empty (env : String → ℝ) (gs : ∀ g∈rule38.conditions, g.Holds .real env) : False :=
  Toolkit.impossible env (gs rule38.conditions[0] (by exact List.getElem_mem ..))
    (gs rule38.conditions[1] (by exact List.getElem_mem ..))

theorem rule38_real : rule38.Holds .real := by
  intro env gs
  exact (r38_empty env gs).elim

theorem r39_empty (env : String → ℝ) (gs : ∀ g∈rule39.conditions, g.Holds .real env) : False :=
  Toolkit.impossible env (gs rule39.conditions[0] (by exact List.getElem_mem ..))
    (gs rule39.conditions[1] (by exact List.getElem_mem ..))

theorem rule39_real : rule39.Holds .real := by
  intro env gs
  exact (r39_empty env gs).elim

theorem r40_empty (env : String → ℝ) (gs : ∀ g∈rule40.conditions, g.Holds .real env) : False :=
  Toolkit.impossible env (gs rule40.conditions[0] (by exact List.getElem_mem ..))
    (gs rule40.conditions[1] (by exact List.getElem_mem ..))

theorem rule40_real : rule40.Holds .real := by
  intro env gs
  exact (r40_empty env gs).elim

theorem r41_empty (env : String → ℝ) (gs : ∀ g∈rule41.conditions, g.Holds .real env) : False :=
  Toolkit.impossible env (gs rule41.conditions[0] (by exact List.getElem_mem ..))
    (gs rule41.conditions[1] (by exact List.getElem_mem ..))

theorem rule41_real : rule41.Holds .real := by
  intro env gs
  exact (r41_empty env gs).elim

theorem r42_empty (env : String → ℝ) (gs : ∀ g∈rule42.conditions, g.Holds .real env) : False :=
  Toolkit.impossible env (gs rule42.conditions[0] (by exact List.getElem_mem ..))
    (gs rule42.conditions[1] (by exact List.getElem_mem ..))

theorem rule42_real : rule42.Holds .real := by
  intro env gs
  exact (r42_empty env gs).elim

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

/-- Over ℂ, a square root defined near `t` (radicand off the negative reals or zero) has its
radicand off the cut at `t` unless the radicand has a double zero there: a radicand with a
simple zero at `t` takes negative real values arbitrarily close to `t`. -/
theorem slitPlane_of_eventually {u : ℂ → ℂ} {u' t : ℂ} (hu : HasStrictDerivAt u u' t)
    (h : ∀ᶠ v in 𝓝 t, u v ∈ Complex.slitPlane ∨ u v = 0) (h0 : u t = 0 → u' ≠ 0) :
    u t ∈ Complex.slitPlane := by
  rcases h.self_of_nhds with hs | hz
  · exact hs
  · exfalso
    have hmap := hu.map_nhds_eq (h0 hz)
    have h' : ∀ᶠ w in 𝓝 (u t), w ∈ Complex.slitPlane ∨ w = 0 := by
      rw [← hmap]; exact Filter.eventually_map.2 h
    rw [hz] at h'
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h'
    have hw := hball (y := ((-(ε / 2) : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith)
    rcases hw with hw | hw
    · rw [Complex.mem_slitPlane_iff] at hw
      simp at hw
      linarith
    · have : (-(ε / 2) : ℝ) = 0 := by exact_mod_cast hw
      linarith

theorem zsplit {K : Type} [DivisionRing K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

set_option maxHeartbeats 3000000 in
/-- RUBI rule30: explicit term by the symbolic derivative. -/
theorem rule30_complex : rule30.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule30.conditions rule30.body rule30.result rule30.integrals
  have hm1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using Interp.toInt?_cast Interp.complex (-1)
  have hm2 : Interp.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using Interp.toInt?_cast Interp.complex (-2)
  have h2 : Interp.complex.toInt? (2 : ℂ) = some 2 := by simpa using Interp.toInt?_cast Interp.complex 2
  have hm11 : Interp.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.complex.toInt? (1 : ℂ) = some 1 := by simpa using Interp.toInt?_cast Interp.complex 1
  have hn3 : Interp.complex.toInt? (3 : ℂ) = some 3 := by simpa using Interp.toInt?_cast Interp.complex 3
  have hn21 : Interp.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : Interp.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using Interp.toInt?_cast Interp.complex 0
  have hn4 : Interp.complex.toInt? (4 : ℂ) = some 4 := by simpa using Interp.toInt?_cast Interp.complex 4
  have hn5 : Interp.complex.toInt? (5 : ℂ) = some 5 := by simpa using Interp.toInt?_cast Interp.complex 5
  have hn6 : Interp.complex.toInt? (6 : ℂ) = some 6 := by simpa using Interp.toInt?_cast Interp.complex 6
  have hn7 : Interp.complex.toInt? (7 : ℂ) = some 7 := by simpa using Interp.toInt?_cast Interp.complex 7
  have hn8 : Interp.complex.toInt? (8 : ℂ) = some 8 := by simpa using Interp.toInt?_cast Interp.complex 8
  have hmm3 : Interp.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using Interp.toInt?_cast Interp.complex (-3)
  have hmm4 : Interp.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using Interp.toInt?_cast Interp.complex (-4)
  have hmm5 : Interp.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using Interp.toInt?_cast Interp.complex (-5)
  have hmm6 : Interp.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using Interp.toInt?_cast Interp.complex (-6)
  have dln : ∀ z : ℂ, Interp.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, Interp.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_open Calc.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (rule30.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkn : Interp.complex.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30, Defined, eval, hkn, hm1, h2] at h0
  have hen : env "n" = (kn : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkn
  have hon1 : Interp.complex.toInt? ((-1 : ℂ) + (kn : ℂ)) = some (-1 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : Interp.complex.toInt? ((kn : ℂ) + (-1 : ℂ)) = some (kn + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : Interp.complex.toInt? ((1 : ℂ) + (kn : ℂ)) = some (1 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : Interp.complex.toInt? ((kn : ℂ) + (1 : ℂ)) = some (kn + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : Interp.complex.toInt? ((-2 : ℂ) + (kn : ℂ)) = some (-2 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : Interp.complex.toInt? ((kn : ℂ) + (-2 : ℂ)) = some (kn + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : Interp.complex.toInt? ((2 : ℂ) + (kn : ℂ)) = some (2 + kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : Interp.complex.toInt? ((kn : ℂ) + (2 : ℂ)) = some (kn + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : Interp.complex.toInt? ((kn : ℂ) - 1) = some (kn - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : Interp.complex.toInt? ((kn : ℂ) - 2) = some (kn - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn1 : Interp.complex.toInt? (-(kn : ℂ) - 1) = some (-kn - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn1 : Interp.complex.toInt? (-(kn : ℂ) + 1) = some (-kn + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn2 : Interp.complex.toInt? (-(kn : ℂ) - 2) = some (-kn - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn2 : Interp.complex.toInt? (-(kn : ℂ) + 2) = some (-kn + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn3 : Interp.complex.toInt? (-(kn : ℂ) - 3) = some (-kn - 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn3 : Interp.complex.toInt? (-(kn : ℂ) + 3) = some (-kn + 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln2 : Interp.complex.toInt? ((2 : ℂ) * (kn : ℂ)) = some (2 * kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn2 : Interp.complex.toInt? ((kn : ℂ) * 2) = some (kn * 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln3 : Interp.complex.toInt? ((3 : ℂ) * (kn : ℂ)) = some (3 * kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn3 : Interp.complex.toInt? ((kn : ℂ) * 3) = some (kn * 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln4 : Interp.complex.toInt? ((4 : ℂ) * (kn : ℂ)) = some (4 * kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn4 : Interp.complex.toInt? ((kn : ℂ) * 4) = some (kn * 4) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0n : Interp.complex.toInt? (-(kn : ℂ)) = some (-kn) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : Interp.complex.toInt? ((kn : ℂ) + -2 + -2) = some (kn + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : Interp.complex.toInt? ((kn : ℂ) + -2 + -1) = some (kn + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : Interp.complex.toInt? ((kn : ℂ) + -2 + 1) = some (kn + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : Interp.complex.toInt? ((kn : ℂ) + -2 + 2) = some (kn + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : Interp.complex.toInt? ((kn : ℂ) + -1 + -2) = some (kn + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : Interp.complex.toInt? ((kn : ℂ) + -1 + -1) = some (kn + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : Interp.complex.toInt? ((kn : ℂ) + -1 + 1) = some (kn + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : Interp.complex.toInt? ((kn : ℂ) + -1 + 2) = some (kn + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : Interp.complex.toInt? ((kn : ℂ) + 1 + -2) = some (kn + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : Interp.complex.toInt? ((kn : ℂ) + 1 + -1) = some (kn + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : Interp.complex.toInt? ((kn : ℂ) + 1 + 1) = some (kn + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : Interp.complex.toInt? ((kn : ℂ) + 1 + 2) = some (kn + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : Interp.complex.toInt? ((kn : ℂ) + 2 + -2) = some (kn + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : Interp.complex.toInt? ((kn : ℂ) + 2 + -1) = some (kn + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : Interp.complex.toInt? ((kn : ℂ) + 2 + 1) = some (kn + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : Interp.complex.toInt? ((kn : ℂ) + 2 + 2) = some (kn + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : Interp.complex.toInt? (env "n" + 1) = some (kn + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : Interp.complex.toInt? (env "n" + 2) = some (kn + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : Interp.complex.toInt? (env "n" + -1) = some (kn + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : Interp.complex.toInt? (env "n" + -2) = some (kn + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hbn0gt : 0 < kn := by
    have h := hcs (.gt (.var "n") (.int (0))) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30])
    simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, Interp.complex, hen, Complex.ext_iff] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have hbn1gt : kn < 1 := by
    have h := hcs (.gt (.int (1)) (.var "n")) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30])
    simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, Interp.complex, hen, Complex.ext_iff] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0))) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.app2 .add (.pow (.var "c") (.int (2))) (.pow (.var "d") (.int (2)))) (.int (0))) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  try simp only [hen, Int.cast_eq_zero, ne_eq] at hc0 hc1 hc2
  have hnza : env "a" ≠ 0 := by
    intro h0a
    have h0b : env "b" = 0 := by simpa [h0a] using hc1
    simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, h0a, h0b] at hc0
  have hnzb : env "b" ≠ 0 := by
    intro h0b
    have h0a : env "a" = 0 := by simpa [h0b] using hc1
    simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, h0b, h0a] at hc0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hnza, hnzb, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hnza, hnzb, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hnza, hnzb, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hnza, hnzb, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hnza, hnzb, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hkn, hknp1, hknp2, hknm1, hknm2, hen, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule30, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hnza, hnzb, hen, hsn1, hsn2, hmln2, hmln3, hmln4, hmrn2, hmrn3, hmrn4, hneg0n, hnegn1, hnegn2, hnegn3, hnegpn1, hnegpn2, hnegpn3, hwn00, hwn01, hwn02, hwn03, hwn10, hwn11, hwn12, hwn13, hwn20, hwn21, hwn22, hwn23, hwn30, hwn31, hwn32, hwn33, hon1, hqn1, hon2, hqn2, hon3, hqn3, hon4, hqn4, Interp.toInt?_cast]
    try have hqnm30 : (kn : ℂ) - 3 ≠ 0 := by exact_mod_cast (show kn - 3 ≠ 0 by omega)
    try have hqnm31 : -3 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn - 3 ≠ 0 by omega)
    try have hqnm20 : (kn : ℂ) - 2 ≠ 0 := by exact_mod_cast (show kn - 2 ≠ 0 by omega)
    try have hqnm21 : -2 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn - 2 ≠ 0 by omega)
    try have hqnm10 : (kn : ℂ) - 1 ≠ 0 := by exact_mod_cast (show kn - 1 ≠ 0 by omega)
    try have hqnm11 : -1 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn - 1 ≠ 0 by omega)
    try have hqnp00 : (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    try have hqnp10 : (kn : ℂ) + 1 ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try have hqnp11 : 1 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try have hqnp20 : (kn : ℂ) + 2 ≠ 0 := by exact_mod_cast (show kn + 2 ≠ 0 by omega)
    try have hqnp21 : 2 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn + 2 ≠ 0 by omega)
    try have hqnp30 : (kn : ℂ) + 3 ≠ 0 := by exact_mod_cast (show kn + 3 ≠ 0 by omega)
    try have hqnp31 : 3 + (kn : ℂ) ≠ 0 := by exact_mod_cast (show kn + 3 ≠ 0 by omega)
    try rw [show (-1 + kn : ℤ) = kn + -1 by ring]
    try rw [show (kn - 1 : ℤ) = kn + -1 by ring]
    try rw [show (-1 + kn : ℤ) = kn + -1 by ring]
    try rw [show (kn + -2 + 1 : ℤ) = kn + -1 by ring]
    try rw [show (kn + 1 + -2 : ℤ) = kn + -1 by ring]
    try rw [show (-2 + (kn + 1) : ℤ) = kn + -1 by ring]
    try rw [show (1 + (kn + -2) : ℤ) = kn + -1 by ring]
    try rw [show (kn + -2 + 2 : ℤ) = kn by ring]
    try rw [show (kn + -1 + 1 : ℤ) = kn by ring]
    try rw [show (kn + 1 + -1 : ℤ) = kn by ring]
    try rw [show (kn + 2 + -2 : ℤ) = kn by ring]
    try rw [show (-2 + (kn + 2) : ℤ) = kn by ring]
    try rw [show (-1 + (kn + 1) : ℤ) = kn by ring]
    try rw [show (1 + (kn + -1) : ℤ) = kn by ring]
    try rw [show (2 + (kn + -2) : ℤ) = kn by ring]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | grind [Complex.sin_sq_add_cos_sq] | (try ring_nf at *); grind)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule32_real : rule32.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule32.conditions rule32.body rule32.result rule32.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule32, Defined, eval, Interp.real, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule32, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule32, Defined, eval, recEnv, Interp.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule32, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rule32_complex : rule32.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule32.conditions rule32.body rule32.result rule32.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule32, Defined, eval, Interp.complex, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule32, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule32, Defined, eval, recEnv, Interp.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule32, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | (rw [Complex.sin_add (env "c")] <;> ring1)
      | (rw [Complex.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule52_real : rule52.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule52.conditions rule52.body rule52.result rule52.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule52, Defined, eval, Interp.real, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule52, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule52, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule52, Defined, eval, recEnv, Interp.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rule52, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rule52, eval, recEnv, Interp.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "a" * env "c") + ((-1 : ℝ) * env "b" * env "d")) * ((((env "a" ^ 2) + (env "b" ^ 2)) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)).add (hΦ1.const_mul ((env "b" ^ 2) * ((((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * ((env "a" ^ 2) + (env "b" ^ 2))))⁻¹))).add (hΦ2.const_mul ((-1 : ℝ) * (env "d" ^ 2) * ((((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)))
    convert hD using 1
    · funext v
      simp [rule52, eval, recEnv, Interp.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rule52, eval, Interp.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rule52_complex : rule52.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule52.conditions rule52.body rule52.result rule52.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule52, Defined, eval, Interp.complex, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule52, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule52, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule52, Defined, eval, recEnv, Interp.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rule52, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rule52, eval, recEnv, Interp.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "a" * env "c") + ((-1 : ℂ) * env "b" * env "d")) * ((((env "a" ^ 2) + (env "b" ^ 2)) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)).add (hΦ1.const_mul ((env "b" ^ 2) * ((((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * ((env "a" ^ 2) + (env "b" ^ 2))))⁻¹))).add (hΦ2.const_mul ((-1 : ℂ) * (env "d" ^ 2) * ((((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)))
    convert hD using 1
    · funext v
      simp [rule52, eval, recEnv, Interp.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rule52, eval, Interp.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.sinh_eq, Complex.cosh_eq, Complex.tanh_eq_sinh_div_cosh, Complex.exp_neg, mul_add, two_mul,
          Complex.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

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

/-- 4.3.2.1 #45 fails over `ℝ` at `f = 0`, `a = 5`, `m = -2`, `n = 3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rule48_fractional_counterexample_real : ¬rule48.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule48 h (by simp [rule48, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 5 else if s = "m" then -2 else if s = "n" then
      3 / 2 else 1)
    (by real_defined [rule48])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule48, h0, h0.ne', pow_pos h0 2])
  real_defined [rule48] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 4.3.2.1 #47 fails over `ℝ` at `f = 0`, `b = 4`, `m = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule50_fractional_counterexample_real : ¬rule50.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule50 h (by simp [rule50, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 4 else if s = "m" then -2 else 1)
    (by real_defined [rule50])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule50, h0, h0.ne', pow_pos h0 2])
  real_defined [rule50] at hΦ

/-- 4.3.2.1 #44 fails over `ℝ` at `f = 0`, `b = 3`, `m = 3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule47_fractional_counterexample_real : ¬rule47.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule47 h (by simp [rule47, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" ∨ s = "m" then 3 else 1)
    (by real_defined [rule47])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule47, h0, h0.ne', pow_pos h0 2])
  real_defined [rule47] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_3_1_2.listRule23
  _root_.OSR.Rubi.S4_3_10.rule5_listRule5
  _root_.OSR.Rubi.S4_3_1_1.rule1_listRule1
  _root_.OSR.Rubi.S4_3_1_1.rule12
  _root_.OSR.Rubi.S4_3_1_1.rule8
  _root_.OSR.Rubi.S4_3_2_1.rule8
  _root_.OSR.Rubi.S4_3_4_1.rule13
  _root_.OSR.Rubi.S4_3_4_1.rule3
  _root_.OSR.Rubi.S4_3_4_2.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule15_listRule15
  _root_.OSR.Rubi.S4_3_4_2.rule4
  _root_.OSR.Rubi.S4_3_1_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule23
  _root_.OSR.Rubi.S4_3_2_1.rule7
  _root_.OSR.Rubi.S4_3_4_1.rule12
  _root_.OSR.Rubi.S4_3_4_1.rule4
  _root_.OSR.Rubi.S4_3_4_2.rule14
  _root_.OSR.Rubi.S4_3_9.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule2
  _root_.OSR.Rubi.S4_3_9.rule16
  _root_.OSR.Rubi.S4_3_9.rule2
  _root_.OSR.Rubi.S4_3_9.rule15
  _root_.OSR.Rubi.S4_3_3_1.rule4
  _root_.OSR.Rubi.S4_3_9.rule21
  _root_.OSR.Rubi.S4_3_9.rule22
  _root_.OSR.Rubi.S4_3_4_2.rule7_listRule7
  _root_.OSR.Rubi.S4_3_11.rule23_listRule19
  _root_.OSR.Rubi.S4_3_11.rule24
  _root_.OSR.Rubi.S4_3_4_2.rule6_listRule6
  _root_.OSR.Rubi.S4_3_1_2.rule1
  _root_.OSR.Rubi.S4_3_2_1.rule24
  _root_.OSR.Rubi.S4_3_3_1.rule19_listRule18
  _root_.OSR.Rubi.S4_3_3_1.rule5
  _root_.OSR.Rubi.S4_3_4_1.rule14
  _root_.OSR.Rubi.S4_3_4_1.rule15
  _root_.OSR.Rubi.S4_3_4_2.rule3
  _root_.OSR.Rubi.S4_3_9.rule19
  _root_.OSR.Rubi.S4_3_1_2.rule23
  _root_.OSR.Rubi.S4_3_4_1.rule2
  _root_.OSR.Rubi.S4_3_4_1.rule1
  _root_.OSR.Rubi.S4_3_9.rule20
  _root_.OSR.Rubi.S4_3_2_3.rule5
  _root_.OSR.Toolkit.crossSum
  _root_.OSR.Rubi.S4_3_3_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule46
  _root_.OSR.Rubi.S4_3_2_1.rule49
  _root_.OSR.Rubi.S4_3_2_1.rule51
  _root_.OSR.Rubi.S4_3_3_1.rule18
  _root_.OSR.Rubi.S4_3_4_2.rule5
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem iv_4 : ∃ n, intValue? (2 * 2 : ℂ) = some n := Toolkit.section4_3_iv _ 4 (by norm_num)

theorem iv_m4 : ∃ n, intValue? (-(2 * 2) : ℂ) = some n := Toolkit.section4_3_iv _ (-4) (by norm_num)

theorem real_ord2 :
    (∀ a, Interp.real.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, Interp.real.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, Interp.real.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, Interp.real.lt 1 a → Interp.real.lt 0 b → ¬a + b + -1 = 0 := by
  simp only [Interp.real]
  refine ⟨fun a h h' => ?_, fun a h => ⟨fun h' => ?_, fun h' => ?_⟩, fun a h h' => ?_,
    fun a b h1 h2 h' => ?_⟩
  · rcases h with h | h <;> linarith
  all_goals linarith

theorem complex_ord2 :
    (∀ a, Interp.complex.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, Interp.complex.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, Interp.complex.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, Interp.complex.lt 1 a → Interp.complex.lt 0 b → ¬a + b + -1 = 0 := by
  simp only [Interp.complex]
  refine ⟨fun a h h' => ?_, fun a h => ⟨fun h' => ?_, fun h' => ?_⟩, fun a h h' => ?_,
    fun a b h1 h2 h' => ?_⟩
  · have h3 := congrArg Complex.re h'
    rcases h with h | rfl
    · simp at h3 h
      linarith [h.1]
    · norm_num at h3
  · have h3 := congrArg Complex.re h'
    simp at h3 h
    linarith [h.1]
  · have h3 := congrArg Complex.re h'
    simp at h3 h
    linarith [h.1]
  · have h3 := congrArg Complex.re h'
    have h4 : ((-2⁻¹ : ℂ)).re = -2⁻¹ := by norm_num
    simp at h3 h h4
    linarith [h.1]
  · have h3 := congrArg Complex.re h'
    simp at h3 h1 h2
    linarith [h1.1, h2.1]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_3_1_2.listRule23
  _root_.OSR.Rubi.S4_3_10.rule5_listRule5
  _root_.OSR.Rubi.S4_3_1_1.rule1_listRule1
  _root_.OSR.Rubi.S4_3_1_1.rule12
  _root_.OSR.Rubi.S4_3_1_1.rule8
  _root_.OSR.Rubi.S4_3_2_1.rule8
  _root_.OSR.Rubi.S4_3_4_1.rule13
  _root_.OSR.Rubi.S4_3_4_1.rule3
  _root_.OSR.Rubi.S4_3_4_2.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule15_listRule15
  _root_.OSR.Rubi.S4_3_4_2.rule4
  _root_.OSR.Rubi.S4_3_1_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule23
  _root_.OSR.Rubi.S4_3_2_1.rule7
  _root_.OSR.Rubi.S4_3_4_1.rule12
  _root_.OSR.Rubi.S4_3_4_1.rule4
  _root_.OSR.Rubi.S4_3_4_2.rule14
  _root_.OSR.Rubi.S4_3_9.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule2
  _root_.OSR.Rubi.S4_3_9.rule16
  _root_.OSR.Rubi.S4_3_9.rule2
  _root_.OSR.Rubi.S4_3_9.rule15
  _root_.OSR.Rubi.S4_3_3_1.rule4
  _root_.OSR.Rubi.S4_3_9.rule21
  _root_.OSR.Rubi.S4_3_9.rule22
  _root_.OSR.Rubi.S4_3_4_2.rule7_listRule7
  _root_.OSR.Rubi.S4_3_11.rule23_listRule19
  _root_.OSR.Rubi.S4_3_11.rule24
  _root_.OSR.Rubi.S4_3_4_2.rule6_listRule6
  _root_.OSR.Rubi.S4_3_1_2.rule1
  _root_.OSR.Rubi.S4_3_2_1.rule24
  _root_.OSR.Rubi.S4_3_3_1.rule19_listRule18
  _root_.OSR.Rubi.S4_3_3_1.rule5
  _root_.OSR.Rubi.S4_3_4_1.rule14
  _root_.OSR.Rubi.S4_3_4_1.rule15
  _root_.OSR.Rubi.S4_3_4_2.rule3
  _root_.OSR.Rubi.S4_3_9.rule19
  _root_.OSR.Rubi.S4_3_1_2.rule23
  _root_.OSR.Rubi.S4_3_4_1.rule2
  _root_.OSR.Rubi.S4_3_4_1.rule1
  _root_.OSR.Rubi.S4_3_9.rule20
  _root_.OSR.Rubi.S4_3_2_3.rule5
  _root_.OSR.Toolkit.crossSum
  _root_.OSR.Rubi.S4_3_3_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule46
  _root_.OSR.Rubi.S4_3_2_1.rule49
  _root_.OSR.Rubi.S4_3_2_1.rule51
  _root_.OSR.Rubi.S4_3_3_1.rule18
  _root_.OSR.Rubi.S4_3_4_2.rule5
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.2.1 #28: raising `m` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
theorem r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body
      rule28.result rule28.integrals := by
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem rule28_fractional_real : rule28.HoldsF .real :=
  r28_holdsF Interp.real PowerExt.real PowerCalc.real S4_3.real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #29: raising `n` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
theorem r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body
      rule29.result rule29.integrals := by
  intro env hcs t hF
  simp [rule29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem rule29_fractional_real : rule29.HoldsF .real :=
  r29_holdsF Interp.real PowerExt.real PowerCalc.real S4_3.real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #30: lowering `n` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
theorem r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body
      rule30.result rule30.integrals := by
  intro env hcs t hF
  simp [rule30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem rule30_fractional_real : rule30.HoldsF .real :=
  r30_holdsF Interp.real PowerExt.real PowerCalc.real S4_3.real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #31: lowering `n` by 2; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
theorem r31_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body
      rule31.result rule31.integrals := by
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem rule31_fractional_real : rule31.HoldsF .real :=
  r31_holdsF Interp.real PowerExt.real PowerCalc.real S4_3.real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #33: rewriting as another integral; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
theorem r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body
      rule33.result rule33.integrals := by
  intro env hcs t hF
  simp [rule33, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem rule33_fractional_real : rule33.HoldsF .real :=
  r33_holdsF Interp.real PowerExt.real PowerCalc.real S4_3.real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #34: lowering `m` by 2 and raising `n` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no
  case. -/
theorem r34_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body
      rule34.result rule34.integrals := by
  intro env hcs t hF
  simp [rule34, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem rule34_fractional_real : rule34.HoldsF .real :=
  r34_holdsF Interp.real PowerExt.real PowerCalc.real S4_3.real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #37: lowering `m` by 2; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
theorem r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body
      rule37.result rule37.integrals := by
  intro env hcs t hF
  simp [rule37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem rule37_fractional_real : rule37.HoldsF .real :=
  r37_holdsF Interp.real PowerExt.real PowerCalc.real S4_3.real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #38: raising `m` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
theorem r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body
      rule38.result rule38.integrals := by
  intro env hcs t hF
  simp [rule38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem rule38_fractional_real : rule38.HoldsF .real :=
  r38_holdsF Interp.real PowerExt.real PowerCalc.real S4_3.real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #39: raising `m` by 1 and lowering `n` by 2; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no
  case. -/
theorem r39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body
      rule39.result rule39.integrals := by
  intro env hcs t hF
  simp [rule39, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem rule39_fractional_real : rule39.HoldsF .real :=
  r39_holdsF Interp.real PowerExt.real PowerCalc.real S4_3.real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #40: raising `m` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
theorem r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body
      rule40.result rule40.integrals := by
  intro env hcs t hF
  simp [rule40, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem rule40_fractional_real : rule40.HoldsF .real :=
  r40_holdsF Interp.real PowerExt.real PowerCalc.real S4_3.real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #41: lowering `n` by 2; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
theorem r41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body
      rule41.result rule41.integrals := by
  intro env hcs t hF
  simp [rule41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem rule41_fractional_real : rule41.HoldsF .real :=
  r41_holdsF Interp.real PowerExt.real PowerCalc.real S4_3.real_sq

omit [CharZero 𝕜] in
/-- 4.3.2.1 #42: raising `n` by 1; over `ℝ`, `a ^ 2 + b ^ 2 = 0` leaves no case. -/
theorem r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (sq : ∀ a b : 𝕜, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) :
    AntiderivRecHoldsF I P "x" rule42.conditions rule42.body
      rule42.result rule42.integrals := by
  intro env hcs t hF
  simp [rule42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : a ^ 2 + b ^ 2 = 0 := by tauto
  have hn : ¬b * c + -(a * d) = 0 := by tauto
  obtain ⟨rfl, rfl⟩ := sq _ _ hz
  simp at hn

theorem rule42_fractional_real : rule42.HoldsF .real :=
  r42_holdsF Interp.real PowerExt.real PowerCalc.real S4_3.real_sq

/-- 4.3.2.1 #43: splitting into two integrals. -/
theorem r4321c43_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body
      rule43.result rule43.integrals := by
  intro env hcs t hF
  simp [rule43, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_of_closed_neg_one hb4.self_of_nhds
  have hg1 : ¬a * c + -(b * d) = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  generalize hw3 : a * c + -(b * d) = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz4
  clear hn1 hn2 hg1 hb20 hb40
  grind

theorem rule43_fractional_real : rule43.HoldsF .real :=
  r4321c43_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.section4_3_real_tand

theorem rule43_fractional_complex : rule43.HoldsF .complex :=
  r4321c43_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.section4_3_complex_tand

omit [CharZero 𝕜] in
/-- 4.3.2.1 #46: lowering `m` by 3 and raising `n` by 1. -/
theorem r4321c46Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule46_nondegenerate.conditions
      rule46_nondegenerate.body
      rule46_nondegenerate.result rule46_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule46_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, hl1, -, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2k := hb2.mono fun x h => Toolkit.section4_3_defined_add_neg_three K h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2n.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => c + d * I.tan (e + f * v)) hb4p.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40, Toolkit.section4_3_pow_add_neg_three K _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hn5 hg1 hb20 hb40 hl1
  grind

theorem rule46_nondegenerate_fractional_real : rule46_nondegenerate.HoldsF .real :=
  r4321c46Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.section4_3_real_tand S4_3.real_ord

theorem rule46_nondegenerate_fractional_complex : rule46_nondegenerate.HoldsF .complex :=
  r4321c46Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.section4_3_complex_tand S4_3.complex_ord

omit [CharZero 𝕜] in
/-- 4.3.2.1 #49: raising `m` by 1 and lowering `n` by 1. -/
theorem r4321c49Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule49_nondegenerate.conditions
      rule49_nondegenerate.body
      rule49_nondegenerate.result rule49_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule49_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, hn2, hn3, hl1, -, -, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => c + d * I.tan (e + f * v)) hb4.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : m + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hg1 hb20 hb40 hl1
  grind

theorem rule49_nondegenerate_fractional_real : rule49_nondegenerate.HoldsF .real :=
  r4321c49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.section4_3_real_tand S4_3.real_ord

theorem rule49_nondegenerate_fractional_complex : rule49_nondegenerate.HoldsF .complex :=
  r4321c49Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.section4_3_complex_tand S4_3.complex_ord

omit [CharZero 𝕜] in
/-- 4.3.2.1 #51: lowering `m` by 2 and `n` by 1. -/
theorem r4321c51Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    AntiderivRecHoldsF I P "x" rule51_nondegenerate.conditions
      rule51_nondegenerate.body
      rule51_nondegenerate.result rule51_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule51_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hx : ¬m + n + -1 = 0 := ord2.2.2.2 _ _ hcs.2.2.2.1 hcs.2.2.2.2.1
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, hn2, hn3, hl1, -, -, hn4⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m + n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * I.tan (e + f * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp'
    (f := fun v => c + d * I.tan (e + f * v)) hb4.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : m + n + -1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hg1 hb20 hb40 hl1
  grind

theorem rule51_nondegenerate_fractional_real : rule51_nondegenerate.HoldsF .real :=
  r4321c51Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.section4_3_real_tand S4_3.real_ord real_ord2

theorem rule51_nondegenerate_fractional_complex : rule51_nondegenerate.HoldsF .complex :=
  r4321c51Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.section4_3_complex_tand S4_3.complex_ord
    complex_ord2

/-- 4.3.2.1 #28 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rule28_fractional_counterexample_complex :
    ¬rule28.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -2 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ rule28.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule28, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      S4_3.iv_2, iv_nonneg]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule28.body := by
    simp [rule28, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((rule28.integrals.lookup s).getD rule28.body)
        * v)
    (fun i hi => by
      have hJ : ((rule28.integrals.lookup i.1).getD rule28.body) = i.2 := by
        simp [rule28] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule28, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    iv_m2, S4_3.iv_neg] at hG

/-- 4.3.2.1 #29 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rule29_fractional_counterexample_complex :
    ¬rule29.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then -2 else 0
  have hcs : ∀ c ∈ rule29.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule29, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      S4_3.iv_2, iv_nonneg]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule29.body := by
    simp [rule29, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((rule29.integrals.lookup s).getD rule29.body)
        * v)
    (fun i hi => by
      have hJ : ((rule29.integrals.lookup i.1).getD rule29.body) = i.2 := by
        simp [rule29] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule29, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    S4_3.iv_2, iv_nonneg, S4_3.iv_neg] at hG

/-- 4.3.2.1 #30 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rule30_fractional_counterexample_complex :
    ¬rule30.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "n" then 2⁻¹ else 0
  have hcs : ∀ c ∈ rule30.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule30, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      S4_3.iv_2, iv_nonneg]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule30.body := by
    simp [rule30, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((rule30.integrals.lookup s).getD rule30.body)
        * v)
    (fun i hi => by
      have hJ : ((rule30.integrals.lookup i.1).getD rule30.body) = i.2 := by
        simp [rule30] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule30, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    S4_3.iv_neg] at hG

/-- 4.3.2.1 #31 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rule31_fractional_counterexample_complex :
    ¬rule31.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "n" then 2 else 0
  have hcs : ∀ c ∈ rule31.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule31, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      S4_3.iv_2, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule31.body := by
    simp [rule31, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((rule31.integrals.lookup s).getD rule31.body)
        * v)
    (fun i hi => by
      have hJ : ((rule31.integrals.lookup i.1).getD rule31.body) = i.2 := by
        simp [rule31] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule31, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    S4_3.iv_2, S4_3.iv_neg] at hG

/-- 4.3.2.1 #33 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rule33_fractional_counterexample_complex :
    ¬rule33.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "n" then -1 else 0
  have hcs : ∀ c ∈ rule33.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule33, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      S4_3.iv_2, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule33.body := by
    simp [rule33, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((rule33.integrals.lookup s).getD rule33.body)
        * v)
    (fun i hi => by
      have hJ : ((rule33.integrals.lookup i.1).getD rule33.body) = i.2 := by
        simp [rule33] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule33, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    S4_3.iv_neg] at hG

/-- 4.3.2.1 #34 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rule34_fractional_counterexample_complex :
    ¬rule34.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 2 else if s = "n" then -2 else 0
  have hcs : ∀ c ∈ rule34.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule34, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      S4_3.iv_2, iv_4, iv_m4, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule34.body := by
    simp [rule34, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((rule34.integrals.lookup s).getD rule34.body)
        * v)
    (fun i hi => by
      have hJ : ((rule34.integrals.lookup i.1).getD rule34.body) = i.2 := by
        simp [rule34] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule34, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    S4_3.iv_2, S4_3.iv_neg] at hG

/-- 4.3.2.1 #37 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rule37_fractional_counterexample_complex :
    ¬rule37.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 2 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ rule37.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule37, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      S4_3.iv_2, iv_4, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule37.body := by
    simp [rule37, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((rule37.integrals.lookup s).getD rule37.body)
        * v)
    (fun i hi => by
      have hJ : ((rule37.integrals.lookup i.1).getD rule37.body) = i.2 := by
        simp [rule37] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule37, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    S4_3.iv_2, S4_3.iv_neg] at hG

/-- 4.3.2.1 #38 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rule38_fractional_counterexample_complex :
    ¬rule38.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else 0
  have hcs : ∀ c ∈ rule38.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule38, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      S4_3.iv_2, iv_m2, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule38.body := by
    simp [rule38, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
    exact (intValue?_eq _ _).2 (by norm_num)
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((rule38.integrals.lookup s).getD rule38.body)
        * v)
    (fun i hi => by
      have hJ : ((rule38.integrals.lookup i.1).getD rule38.body) = i.2 := by
        simp [rule38] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule38, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    S4_3.iv_2, S4_3.iv_neg] at hG

/-- 4.3.2.1 #39 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rule39_fractional_counterexample_complex :
    ¬rule39.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else if s = "n" then 2 else 0
  have hcs : ∀ c ∈ rule39.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule39, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      S4_3.iv_2, iv_m2, iv_4, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule39.body := by
    simp [rule39, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((rule39.integrals.lookup s).getD rule39.body)
        * v)
    (fun i hi => by
      have hJ : ((rule39.integrals.lookup i.1).getD rule39.body) = i.2 := by
        simp [rule39] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule39, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    S4_3.iv_2, S4_3.iv_neg] at hG

/-- 4.3.2.1 #40 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rule40_fractional_counterexample_complex :
    ¬rule40.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ rule40.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule40, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      S4_3.iv_2, iv_m2, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule40.body := by
    simp [rule40, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((rule40.integrals.lookup s).getD rule40.body)
        * v)
    (fun i hi => by
      have hJ : ((rule40.integrals.lookup i.1).getD rule40.body) = i.2 := by
        simp [rule40] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule40, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    S4_3.iv_neg] at hG

/-- 4.3.2.1 #41 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rule41_fractional_counterexample_complex :
    ¬rule41.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then 2 else 0
  have hcs : ∀ c ∈ rule41.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule41, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      S4_3.iv_2, iv_4, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule41.body := by
    simp [rule41, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((rule41.integrals.lookup s).getD rule41.body)
        * v)
    (fun i hi => by
      have hJ : ((rule41.integrals.lookup i.1).getD rule41.body) = i.2 := by
        simp [rule41] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule41, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    S4_3.iv_neg] at hG

/-- 4.3.2.1 #42 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rule42_fractional_counterexample_complex :
    ¬rule42.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then -2 else 0
  have hcs : ∀ c ∈ rule42.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule42, CondF, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      S4_3.iv_2, iv_m2, iv_m4, iv_nonneg]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule42.body := by
    simp [rule42, DefinedF, evalF, PowerExt.complex, Interp.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalF Interp.complex PowerExt.complex
      (Function.update env "x" 0) ((rule42.integrals.lookup s).getD rule42.body)
        * v)
    (fun i hi => by
      have hJ : ((rule42.integrals.lookup i.1).getD rule42.body) = i.2 := by
        simp [rule42] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rule42, DefinedF, evalF, recEnv, PowerExt.complex, Interp.complex, env,
    Function.update,
    S4_3.iv_2, iv_nonneg, S4_3.iv_neg] at hG

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.2.1 #33: splitting into two integrals. -/
theorem rubi4321r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule36.conditions
      rule36.body rule36.result
      rule36.integrals := by
  intro env hcs t hF
  simp [rule36, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.section4_5StatedMore_noInt_3_2 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbd0 := fc.tan_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne hbe.self_of_nhds (K.ne_of_closed_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hg1 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1 h2
  simp only [fc.tan_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) 2 = z1 at *
  generalize I.root (c + d * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz3 : a + b * (sn1 * cs1⁻¹) = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem rule36_fractional_real : rule36.HoldsF .real :=
  rubi4321r33_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real FunCalc.real

theorem rule36_fractional_complex : rule36.HoldsF .complex :=
  rubi4321r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex FunCalc.complex

end

end OSR.Rubi.S4_3_2_1
