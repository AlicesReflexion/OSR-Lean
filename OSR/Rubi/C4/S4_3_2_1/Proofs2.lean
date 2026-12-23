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
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialCarry
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_2_1

section
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rule46_nondegenerate : CRule := { rule46 with id := rule46.id ++ "_nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)), (.gt (.var "m") (.int 2)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "m")))] ++ [(.ne (.var "d") (.int 0)), (.ne (.var "f") (.int 0))] }

def rule49_nondegenerate : CRule := { rule49 with id := rule49.id ++ "_nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)), (.gt (.int (-1)) (.var "m")), (.gt (.var "n") (.int 0)), (.int (.app2 .mul (.int 2) (.var "m")))] ++ [(.ne (.var "f") (.int 0))] }

def rule51_nondegenerate : CRule := { rule51 with id := rule51.id ++ "_nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)), (.gt (.var "m") (.int 1)), (.gt (.var "n") (.int 0)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem r4321c46_d_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule46.conditions ++ extra) rule46.body rule46.result rule46.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule46.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule46.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.residual_defined_of_holds rule46.body rule46.result rule46.integrals[0]!.2 _ valid env gs t hs
  norm_num [rule46,Defined,eval,Interp.real,recEnv] at H
  tauto

theorem r4331c18_d_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (S4_3_3_1.rule18.conditions ++ extra) S4_3_3_1.rule18.body S4_3_3_1.rule18.result S4_3_3_1.rule18.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ S4_3_3_1.rule18.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) S4_3_3_1.rule18.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.residual_defined_of_holds S4_3_3_1.rule18.body S4_3_3_1.rule18.result S4_3_3_1.rule18.integrals[0]!.2 _ valid env gs t hs
  norm_num [S4_3_3_1.rule18,Defined,eval,Interp.real,recEnv] at H
  tauto

theorem r4342c5_d_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (S4_3_4_2.rule5.conditions ++ extra) S4_3_4_2.rule5.body S4_3_4_2.rule5.result S4_3_4_2.rule5.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ S4_3_4_2.rule5.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) S4_3_4_2.rule5.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.residual_defined_of_holds S4_3_4_2.rule5.body S4_3_4_2.rule5.result S4_3_4_2.rule5.integrals[0]!.2 _ valid env gs t hs
  norm_num [S4_3_4_2.rule5,Defined,eval,Interp.real,recEnv] at H
  tauto

end

section
open OSR OSR.Calculus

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

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

theorem rule43_fractional_complex : rule43.HoldsF .complex :=
  r4321c43_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.hasDerivAt_complex_interp_tan_linear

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
  have hb2k := hb2.mono fun x h => Toolkit.powDefined_add_neg_three K h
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
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40, Toolkit.pow_add_neg_three K _ hb20]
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
  r4321c46Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.hasDerivAt_real_interp_tan_linear Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule46_nondegenerate_fractional_complex : rule46_nondegenerate.HoldsF .complex :=
  r4321c46Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.hasDerivAt_complex_interp_tan_linear Toolkit.complex_ne_of_one_lt_or_lt_neg_one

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
  r4321c49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.hasDerivAt_real_interp_tan_linear Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule49_nondegenerate_fractional_complex : rule49_nondegenerate.HoldsF .complex :=
  r4321c49Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.hasDerivAt_complex_interp_tan_linear Toolkit.complex_ne_of_one_lt_or_lt_neg_one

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
  r4321c51Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.hasDerivAt_real_interp_tan_linear Toolkit.real_ne_of_one_lt_or_lt_neg_one Toolkit.real_order_exclusions

theorem rule51_nondegenerate_fractional_complex : rule51_nondegenerate.HoldsF .complex :=
  r4321c51Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.hasDerivAt_complex_interp_tan_linear Toolkit.complex_ne_of_one_lt_or_lt_neg_one
    Toolkit.complex_order_exclusions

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
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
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

theorem rule36_fractional_complex : rule36.HoldsF .complex :=
  rubi4321r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex FunCalc.complex

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule45_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule45.x rule45.conditions rule45.body rule45.result
      rule45.integrals rule45.substs :=
  antiderivSubstHoldsF_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have h0a : env "a" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0b : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have he : env "a" ^ 2 + env "b" ^ 2 = 0 := by simpa [evalF, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.mul (.var (m := "a") (by decide) (by decide)) (.var (m :=
      "b") (by decide) (by decide))) (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.line_scaled (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_tan A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.tan u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.tan
      w) hφ0) ▸ K.base_ne (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨hcos, hcos, (env "a" + env "b" * I.tan u), (env "a" * env "b" ^ 2), 1, hr0,
      (mul_ne_zero h0a (pow_ne_zero 2 h0b)), one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb
      hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.spot_of v (env "b" * I.tan u) (env "b" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.tan u) "x" = env "b" * I.tan u :=
      Function.update_self ..
    have hT : evalF I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (P.pow (env "b") ((2 : ℤ) : 𝕜) + (env "a" * (env "b" * I.tan u))) = N.mon (-1) 1 (-2)
      0 := N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat, K.pow_two]
          linear_combination env "b" * I.tan u * he)
      hq
    have g2 : (env "a" + (env "b" * I.tan u)) = N.mon 1 0 0 0 := N.mon_self ha
    have vg2 : evalF I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.tan w))) hφ).trans g2
    exact Mono.congr (.right (.mul (.shift (m := "m") (z := -1) K (.app2 _ (S.var (by decide))
      (.to_var (hT.trans hy.symm))) vg2 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env "m" + (((-1 : ℤ) :
      𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring)))
      (.of_agree (.pow (.of_value ⟨trivial, ⟨⟨trivial, ((Fixed.inv K (.var (m := "b") (by decide) (by
      decide)) h0b) _ (.update (x := "x") (N := "I1") _)).1⟩, trivial⟩⟩ (.trans (show (env "c" +
      ((env "d" * P.pow (env "b") ((-1 : ℤ) : 𝕜)) * (env "b" * I.tan u))) = (env "c" + (env "d" *
      I.tan u)) from (by
          push_cast
          rw [K.pow_neg_one]
          field_simp))
      (congrArg (fun w => (env "c" + (env "d" * I.tan w))) hφ).symm)) (S.var (by decide)) (by
      decide)))) (.pow K ⟨⟨(square_defined trivial), ⟨trivial, trivial⟩⟩, g1⟩ (.lit (-1)))) (by ring)
      (by ring) (by ring) (by ring)

theorem rule45_fractional_complex : CRule.HoldsF rule45 .complex :=
  rule45_substF PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule32_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.reduction (derivative% rule32) rfl (by decide) fun env hc x hF => ?_
  simp only [rule32, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, hq1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hn1 : a + b * I.tan (e + f * x) ≠ 0 := fun h => H5 (by
      linear_combination (c + d * I.tan (e + f * x)) * h)
  have hn2 : a + b * I.tan (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * I.tan (e + f * x) ≠ 0 := fun h => H5 (by
      linear_combination (a + b * I.tan (e + f * x)) * h)
  have hn4 : c + d * I.tan (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨H4, hn2⟩, H4, hn4⟩, ⟨H1, H1⟩, ?_⟩
  generalize I.tan (e + f * x) = X1 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : c + d * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule32_fractional_complex : rule32.HoldsF .complex := rule32_reduction Laws.complex

theorem rule35_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.reduction (derivative% rule35) rfl (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6⟩ := hc
  have hv1 : a * c - b * d ≠ 0 := fun h => mul_ne_zero (pow_ne_zero 2 H3) H2 (by
      linear_combination (a * c + b * d) * h + d ^ 2 * hq1)
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.half_pow (v := a + b * I.tan (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.tan (e + f * x)) 2 * (a + b * I.tan (e + f * x))) 1 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : a * c + -1 * b * d ≠ 0 := fun h => hv1 (by linear_combination h)
  refine ⟨⟨⟨H9, hr1⟩, ⟨H9, H9, hr1⟩, H9, H10⟩, ⟨hn1, mul_ne_zero (H3) (H2)⟩, ?_⟩
  refine eq_of_relation ((2 * d * I.root (a + b * I.tan (e + f * x)) 2 * (a * c ^ 2 * I.tan
      (e + f * x) + a * c * d + a * d ^ 2 * I.tan (e + f * x) - b * c * d * I.tan (e + f * x))) /
      (a * (c + d * I.tan (e + f * x)) * (a * c - b * d) * (c ^ 2 + d ^ 2))) hq1 ?_
  rw [show a * c - b * d = a * c + -1 * b * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : a * c + -1 * b * d = D1 at *
  generalize eD2 : c ^ 2 + d ^ 2 = D2 at *
  generalize eD3 : c + d * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule35_fractional_complex : rule35.HoldsF .complex := rule35_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule28` where the denominators of the result are not zero. -/
def rule28_nondegenerate : CRule := {rule28 with
  id := rule28.id ++ "_nondegenerate"
  conditions := rule28.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rule28_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule28_nondegenerate.conditions rule28_nondegenerate.body
        rule28_nondegenerate.result rule28_nondegenerate.integrals := by
  refine L.reduction (derivative% rule28_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule28_nondegenerate, rule28, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, hq2, Ho1, H3⟩ := hc
  obtain rfl : m = -n - 1 := by linear_combination hq2
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n - 1) + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n - 1) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n - 1) + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n - 1) * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : 2 * f * (-n - 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * f * (-n - 1) * (b * c + -1 * a * d) = 2 * (n + 1) * f * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨⟨H6, hp4.1⟩, H6, H7⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn3⟩, mul_ne_zero (by norm_num) (hv1)⟩,
      fun _ => FnDeriv.tan L.fn H6 rfl, fun _ => FnDeriv.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.tan (e + f * x)) (-n - 1) * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) ^ 2) / (2 * a * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : -n - 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (-n - 1) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -n - 1 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule28_nondegenerate_fractional_complex : rule28_nondegenerate.HoldsF .complex :=
    rule28_nondegenerate_reduction Laws.complex .complex

/-- `rule29` where the denominators of the result are not zero. -/
def rule29_nondegenerate : CRule := {rule29 with
  id := rule29.id ++ "_nondegenerate"
  conditions := rule29.conditions ++ [.ne (.app2 .add (.var "n") (.int 1)) (.int 0), .ne (.var "f")
      (.int 0)]}

theorem rule29_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29_nondegenerate.conditions rule29_nondegenerate.body
        rule29_nondegenerate.result rule29_nondegenerate.integrals := by
  refine L.reduction (derivative% rule29_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule29_nondegenerate, rule29, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, hq2, -, H3, H4⟩ := hc
  obtain rfl : m = -n - 1 := by linear_combination hq2
  have hv1 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  have hv2 : a * c - b * d ≠ 0 := fun h => (mul_ne_zero H2 (pow_ne_zero 2 hv1))
      (by linear_combination (-1) * ((a * c + b * d) * h + (-c ^ 2) * hq1))
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n - 1) + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n - 1) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : f * (-n - 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show f * (-n - 1) * (c ^ 2 + d ^ 2) = (-1) * (n + 1) * f * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H2)
  have hn2 : a * c + -1 * b * d ≠ 0 := fun h => hv2 (by linear_combination h)
  refine ⟨⟨⟨H7, H6⟩, H7, hp1.1⟩, ⟨⟨⟨⟨⟨H7, H6⟩, H7, hp1.1⟩, hn1⟩, hn2⟩,
      fun _ => FnDeriv.tan L.fn H7 rfl, fun _ => FnDeriv.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.tan (e + f * x)) (-n - 1) * P.pow (c + d * I.tan
      (e + f * x)) n * d * (c + d * I.tan (e + f * x)) * (c * I.tan (e + f * x) + d)) /
      ((a + b * I.tan (e + f * x)) * (a * c - b * d) * (c ^ 2 + d ^ 2))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : -n - 1 ≠ 0 := fun h => H3 (by linear_combination -h)
  rw [show a * c - b * d = a * c + -1 * b * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (-n - 1) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -n - 1 = D2 at *
  generalize eD3 : c ^ 2 + d ^ 2 = D3 at *
  generalize eD4 : a * c + -1 * b * d = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule29_nondegenerate_fractional_complex : rule29_nondegenerate.HoldsF .complex :=
    rule29_nondegenerate_reduction Laws.complex

/-- `rule30` where the denominators of the result are not zero. -/
def rule30_nondegenerate : CRule := {rule30 with
  id := rule30.id ++ "_nondegenerate"
  conditions := rule30.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rule30_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions rule30_nondegenerate.body
        rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  refine L.reduction (derivative% rule30_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule30_nondegenerate, rule30, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, hq1, H2, Hg1, Ho1, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H6, hp2.1⟩, H6⟩, ⟨⟨⟨⟨H6, H5⟩, H6, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (H1)) (H3)) (H7)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H1)⟩,
      fun _ => FnDeriv.tan L.fn H6 rfl, fun _ => FnDeriv.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_relation ((P.pow (c + d * I.tan (e + f * x)) n * (a * c * d * n * I.tan
      (e + f * x) ^ 2 - a * c * d - a * d ^ 2 * n * I.tan (e + f * x) - a * d ^ 2 * I.tan
      (e + f * x) - b * c ^ 2 * I.tan (e + f * x) ^ 2 + b * c * d * n * I.tan
      (e + f * x) ^ 3 - b * c * d * I.tan (e + f * x) ^ 3 - b * d ^ 2 * n * I.tan
      (e + f * x) ^ 2)) / (2 * a * (c + d * I.tan (e + f * x)) * (a + b * I.tan (e + f * x)) ^ 2 *
      (a * d - b * c))) hq1 ?_
  have hx1 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF .complex :=
    rule30_nondegenerate_reduction Laws.complex

/-- `rule31` where the denominators of the result are not zero. -/
def rule31_nondegenerate : CRule := {rule31 with
  id := rule31.id ++ "_nondegenerate"
  conditions := rule31.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rule31_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule31_nondegenerate.conditions rule31_nondegenerate.body
        rule31_nondegenerate.result rule31_nondegenerate.integrals := by
  refine L.reduction (derivative% rule31_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule31_nondegenerate, rule31, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, hq1, H2, Ho1, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.tan (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.tan
      (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H6, hp3.1⟩, H6⟩, ⟨⟨⟨⟨H6, hp1.1⟩, H6, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (hv1)) (H3)) (H7)⟩, mul_ne_zero (by norm_num) (pow_ne_zero _ (hv1))⟩,
      fun _ => FnDeriv.tan L.fn H6 rfl, fun _ => FnDeriv.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (c + d * I.tan (e + f * x)) n * (a * c + a * d * n * I.tan
      (e + f * x) + a * d * I.tan (e + f * x) + b * d * n * I.tan (e + f * x) ^ 2))) / (2 * a ^ 2 *
      (c + d * I.tan (e + f * x)) * (a + b * I.tan (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule31_nondegenerate_fractional_complex : rule31_nondegenerate.HoldsF .complex :=
    rule31_nondegenerate_reduction Laws.complex

/-- `rule33` where the denominators of the result are not zero. -/
def rule33_nondegenerate : CRule := {rule33 with
  id := rule33.id ++ "_nondegenerate"
  conditions := rule33.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rule33_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions rule33_nondegenerate.body
        rule33_nondegenerate.result rule33_nondegenerate.integrals := by
  refine L.reduction (derivative% rule33_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule33_nondegenerate, rule33, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, hq1, H2, -, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H6, H5⟩, H6⟩, ⟨⟨⟨⟨H6, hp1.1⟩, H6, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (H3)) (H1)) (H7)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H1)⟩,
      fun _ => FnDeriv.tan L.fn H6 rfl, fun _ => FnDeriv.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_relation ((P.pow (c + d * I.tan (e + f * x)) n * I.tan (e + f * x) ^ 2 *
      (a * d * n + a * d - b * c + b * d * n * I.tan (e + f * x))) / (2 * a * (a + b * I.tan
      (e + f * x)) ^ 2 * (a * d - b * c))) hq1 ?_
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule33_nondegenerate_fractional_complex : rule33_nondegenerate.HoldsF .complex :=
    rule33_nondegenerate_reduction Laws.complex

/-- `rule34` where the denominators of the result are not zero. -/
def rule34_nondegenerate : CRule := {rule34 with
  id := rule34.id ++ "_nondegenerate"
  conditions := rule34.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "f") (.int 0)]}

theorem rule34_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule34_nondegenerate.conditions rule34_nondegenerate.body
        rule34_nondegenerate.result rule34_nondegenerate.integrals := by
  refine L.reduction (derivative% rule34_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule34_nondegenerate, rule34, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, Ho2, -, -, H3, H4⟩ := hc
  have hv1 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  have hv2 : a * d + b * c ≠ 0 := fun h => (mul_ne_zero H2 (pow_ne_zero 2 hv1))
      (by linear_combination (-1) * ((a * d - b * c) * h + (-d ^ 2) * hq1))
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 2) (r := P.pow (a + b * I.tan
      (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 2 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1 (-3) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : d * f * (b * c + a * d) * (n + 1) ≠ 0 := by
    rw [show d * f * (b * c + a * d) * (n + 1) = (n + 1) * d * f * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (H4)) (hv2)
  have hn3 : d * (b * c + a * d) * (n + 1) ≠ 0 := by
    rw [show d * (b * c + a * d) * (n + 1) = (n + 1) * d * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H3)) (hv2)
  refine ⟨⟨⟨⟨H7, hp1.1⟩, H7, hp2.1⟩, H7⟩, ⟨⟨⟨⟨⟨H7, hp1.1⟩, H7, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.tan L.fn H7 rfl, fun _ => FnDeriv.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) * (a ^ 2 * c * d * m + a ^ 2 * c * d * n - a ^ 2 * c * d +
      a ^ 2 * d ^ 2 * m * I.tan (e + f * x) - 2 * a ^ 2 * d ^ 2 * I.tan
      (e + f * x) - a * b * c ^ 2 * m + 2 * a * b * c ^ 2 - a * b * c * d * m * I.tan
      (e + f * x) + 2 * a * b * c * d * n * I.tan (e + f * x) + 4 * a * b * c * d * I.tan
      (e + f * x) + b ^ 2 * c * d * n * I.tan (e + f * x) ^ 2 + b ^ 2 * c * d * I.tan
      (e + f * x) ^ 2))) / (d * (n + 1) * (a + b * I.tan (e + f * x)) ^ 3 * (a * d + b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn4 : b * c + a * d ≠ 0 := fun h => hv2 (by linear_combination h)
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show a * d + b * c = b * c + a * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + a * d = D2 at *
  generalize eD3 : n + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex :=
    rule34_nondegenerate_reduction Laws.complex .complex

/-- `rule37` where the denominators of the result are not zero. -/
def rule37_nondegenerate : CRule := {rule37 with
  id := rule37.id ++ "_nondegenerate"
  conditions := rule37.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "f") (.int 0)]}

theorem rule37_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37_nondegenerate.conditions rule37_nondegenerate.body
        rule37_nondegenerate.result rule37_nondegenerate.integrals := by
  refine L.reduction (derivative% rule37_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule37_nondegenerate, rule37, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, ⟨k1, hi1⟩, Ho1, H3, -, -, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1
      (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2 + -1) (r :=
      P.pow (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1
      (-3) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H8, hp1.1⟩, H8, H9⟩, H8⟩, ⟨⟨⟨⟨⟨H8, hp1.1⟩, H8, hp2.1⟩, mul_ne_zero (mul_ne_zero (H4)
      (H5)) (H3)⟩, mul_ne_zero (H4) (H3)⟩, fun _ => FnDeriv.tan L.fn H8 rfl,
      fun _ => FnDeriv.tan L.fn H8 rfl⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.tan
      (e + f * x)) n * (a * c * I.tan (e + f * x) * (k1 : 𝕜) - 4 * a * c * I.tan
      (e + f * x) + 2 * a * d * n + 2 * a * d + b * c * I.tan (e + f * x) ^ 2 *
      (k1 : 𝕜) - 4 * b * c * I.tan (e + f * x) ^ 2 + b * c * (k1 : 𝕜) - 4 * b * c + 2 * b * d * n *
      I.tan (e + f * x) + b * d * I.tan (e + f * x) * (k1 : 𝕜) - 2 * b * d * I.tan (e + f * x))) /
      (d * (2 * n + (k1 : 𝕜) - 2) * (a + b * I.tan (e + f * x)) ^ 3)) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  rw [show 2 * n + (k1 : 𝕜) - 2 = 2 * ((k1 : 𝕜) / 2 + n + -1 * 1) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule37_nondegenerate_fractional_complex : rule37_nondegenerate.HoldsF .complex :=
    rule37_nondegenerate_reduction Laws.complex

/-- `rule39` where the denominators of the result are not zero. -/
def rule39_nondegenerate : CRule := {rule39 with
  id := rule39.id ++ "_nondegenerate"
  conditions := rule39.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rule39_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule39_nondegenerate.conditions rule39_nondegenerate.body
        rule39_nondegenerate.result rule39_nondegenerate.integrals := by
  refine L.reduction (derivative% rule39_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule39_nondegenerate, rule39, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, Ho2, -, -, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.tan (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.tan
      (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : m ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * f * m ≠ 0 := by
    rw [show 2 * a * f * m = 2 * a * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H3)) (hn1)
  have hn3 : 2 * a ^ 2 * m ≠ 0 := by
    rw [show 2 * a ^ 2 * m = 2 * m * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ hv1)
  refine ⟨⟨⟨⟨H6, hp4.1⟩, H6, hp5.1⟩, H6⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.tan L.fn H6 rfl, fun _ => FnDeriv.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * (a * c * m + 2 * a * d * m * I.tan (e + f * x) - a * d * n * I.tan
      (e + f * x) + a * d * I.tan (e + f * x) + b * d * m * I.tan
      (e + f * x) ^ 2 - b * d * n * I.tan (e + f * x) ^ 2 + b * d * I.tan (e + f * x) ^ 2))) /
      (2 * m * a ^ 2 * (a + b * I.tan (e + f * x)) * (c + d * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule39_nondegenerate_fractional_complex : rule39_nondegenerate.HoldsF .complex :=
    rule39_nondegenerate_reduction Laws.complex .complex

/-- `rule40` where the denominators of the result are not zero. -/
def rule40_nondegenerate : CRule := {rule40 with
  id := rule40.id ++ "_nondegenerate"
  conditions := rule40.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rule40_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule40_nondegenerate.conditions rule40_nondegenerate.body
        rule40_nondegenerate.result rule40_nondegenerate.integrals := by
  refine L.reduction (derivative% rule40_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule40_nondegenerate, rule40, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, -, -, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : 2 * f * m * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * f * m * (b * c + -1 * a * d) = (-2) * f * m * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)) (hn2)
  have hn4 : 2 * a * m * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * a * m * (b * c + -1 * a * d) = (-2) * a * m * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (hn1)) (hn2)
  refine ⟨⟨⟨⟨H6, hp4.1⟩, H6, H7⟩, H6⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn3⟩, hn4⟩,
      fun _ => FnDeriv.tan L.fn H6 rfl, fun _ => FnDeriv.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) ^ 2 * (a * d * n + a * d + b * c * m + b * d * m * I.tan
      (e + f * x) + b * d * n * I.tan (e + f * x) + b * d * I.tan (e + f * x)))) / (2 * a * m *
      (a + b * I.tan (e + f * x)) * (a * d - b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule40_nondegenerate_fractional_complex : rule40_nondegenerate.HoldsF .complex :=
    rule40_nondegenerate_reduction Laws.complex .complex

/-- `rule41` where the denominators of the result are not zero. -/
def rule41_nondegenerate : CRule := {rule41 with
  id := rule41.id ++ "_nondegenerate"
  conditions := rule41.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rule41_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule41_nondegenerate.conditions rule41_nondegenerate.body
        rule41_nondegenerate.result rule41_nondegenerate.integrals := by
  refine L.reduction (derivative% rule41_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule41_nondegenerate, rule41, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, H3, -, -, H4⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.tan (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.tan
      (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H7, H6⟩, H7, hp4.1⟩, H7⟩, ⟨⟨⟨⟨⟨H7, H6⟩, H7, hp1.1⟩, mul_ne_zero (H4) (H3)⟩,
      mul_ne_zero (hv1) (H3)⟩, fun _ => FnDeriv.tan L.fn H7 rfl, fun _ => FnDeriv.tan L.fn H7 rfl⟩,
      ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * d * m * I.tan (e + f * x))) / (a * (m + n - 1) * (a + b * I.tan
      (e + f * x)) * (c + d * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  rw [show m + n - 1 = m + n + -1 * 1 by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : m + n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule41_nondegenerate_fractional_complex : rule41_nondegenerate.HoldsF .complex :=
    rule41_nondegenerate_reduction Laws.complex

/-- `rule42` where the denominators of the result are not zero. -/
def rule42_nondegenerate : CRule := {rule42 with
  id := rule42.id ++ "_nondegenerate"
  conditions := rule42.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rule42_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule42_nondegenerate.conditions rule42_nondegenerate.body
        rule42_nondegenerate.result rule42_nondegenerate.integrals := by
  refine L.reduction (derivative% rule42_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule42_nondegenerate, rule42, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, -, -, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show f * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * f * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H3)) (H2)
  have hn3 : a * (c ^ 2 + d ^ 2) * (n + 1) ≠ 0 := by
    rw [show a * (c ^ 2 + d ^ 2) * (n + 1) = (n + 1) * a * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hv1)) (H2)
  refine ⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, H6⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.tan L.fn H6 rfl, fun _ => FnDeriv.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * d * m * I.tan (e + f * x) * (c + d * I.tan (e + f * x)))) / (a * (n + 1) *
      (a + b * I.tan (e + f * x)) * (c ^ 2 + d ^ 2))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c ^ 2 + d ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule42_nondegenerate_fractional_complex : rule42_nondegenerate.HoldsF .complex :=
    rule42_nondegenerate_reduction Laws.complex .complex

/-- `rule47` where the denominators of the result are not zero. -/
def rule47_nondegenerate : CRule := {rule47 with
  id := rule47.id ++ "_nondegenerate"
  conditions := rule47.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int
      (-1))) (.int 0)]}

theorem rule47_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule47_nondegenerate.conditions rule47_nondegenerate.body
        rule47_nondegenerate.result rule47_nondegenerate.integrals := by
  refine L.reduction (derivative% rule47_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule47_nondegenerate, rule47, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3, ⟨k1, hi1⟩, Ho1, -, -, -, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1
      (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2 + -1) (r :=
      P.pow (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1
      (-3) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 3) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1
      (-3) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : 2 * n + (k1 : 𝕜) - 2 ≠ 0 := fun h => H8 (by linear_combination (1 / 2) * h)
  have hn2 : d * f * ((k1 : 𝕜) / 2 + n + -1 * 1) ≠ 0 := by
    rw [show d * f * ((k1 : 𝕜) / 2 + n + -1 * 1) = (1 / 2) * d * f * (2 * n + (k1 : 𝕜) - 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H5)) (hn1)
  have hn3 : d * ((k1 : 𝕜) / 2 + n + -1 * 1) ≠ 0 := by
    rw [show d * ((k1 : 𝕜) / 2 + n + -1 * 1) = (1 / 2) * d * (2 * n + (k1 : 𝕜) - 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn1)
  refine ⟨⟨⟨⟨H11, hp5.1⟩, H11, H12⟩, H11, H11⟩, ⟨⟨⟨⟨⟨H11, hp1.1⟩, H11, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.tan L.fn H11 rfl, fun _ => FnDeriv.tan L.fn H11 rfl⟩, ?_⟩
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : (k1 : 𝕜) / 2 + n + -1 * 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + n + -1 * 1 = (1 / 2) * (2 * n + (k1 : 𝕜) - 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule47_nondegenerate_fractional_real : rule47_nondegenerate.HoldsF .real :=
    rule47_nondegenerate_reduction Laws.real

theorem rule47_nondegenerate_fractional_complex : rule47_nondegenerate.HoldsF .complex :=
    rule47_nondegenerate_reduction Laws.complex

theorem rule48_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.reduction (derivative% rule48) rfl (by decide) fun env hc x hF => ?_
  simp only [rule48, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3, Ho1, Ho2, Ho3, ⟨k1, hi1⟩, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.tan (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.tan
      (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) = (1 / 2) * ((k1 : 𝕜) + 2) * f *
        (a ^ 2 + b ^ 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (H2)
  have hn3 : ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) = (1 / 2) * ((k1 : 𝕜) + 2) * (a ^ 2 + b ^ 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  refine ⟨⟨⟨⟨H10, hp1.1⟩, H10, hp5.1⟩, H10, H10⟩, ⟨⟨⟨⟨⟨H10, hp1.1⟩, H10, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.tan L.fn H10 rfl, fun _ => FnDeriv.tan L.fn H10 rfl⟩, ?_⟩
  have hx1 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 1 = D2 at *
  generalize eD3 : a ^ 2 + b ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule48_fractional_real : rule48.HoldsF .real := rule48_reduction Laws.real .real

theorem rule48_fractional_complex : rule48.HoldsF .complex := rule48_reduction Laws.complex .complex

theorem rule50_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule50.conditions rule50.body rule50.result rule50.integrals := by
  refine L.reduction (derivative% rule50) rfl (by decide) fun env hc x hF => ?_
  simp only [rule50, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3, ⟨k1, hi1⟩, Ho1, -, -, -, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : f * ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) * (b * c + -1 * a * d) = (-1 / 2) *
        ((k1 : 𝕜) + 2) * f * (a * d - b * c) * (a ^ 2 + b ^ 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (hn2)) (H2)
  have hn4 : ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) * (b * c + -1 * a * d) = (-1 / 2) *
        ((k1 : 𝕜) + 2) * (a * d - b * c) * (a ^ 2 + b ^ 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H2)
  refine ⟨⟨⟨⟨H10, hp1.1⟩, H10, H11⟩, H10, H10⟩, ⟨⟨⟨⟨⟨H10, hp1.1⟩, H10, hp2.1⟩, hn3⟩, hn4⟩,
      fun _ => FnDeriv.tan L.fn H10 rfl, fun _ => FnDeriv.tan L.fn H10 rfl⟩, ?_⟩
  have hn5 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : a ^ 2 + b ^ 2 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule50_fractional_real : rule50.HoldsF .real := rule50_reduction Laws.real .real

theorem rule50_fractional_complex : rule50.HoldsF .complex := rule50_reduction Laws.complex .complex

end

end OSR.Rubi.S4_3_2_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_3_2_1.rule46_fractional_complex : OSR.Rubi.S4_3_2_1.rule46.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_3_2_1.rule46_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_3_2_1.rule46, OSR.Rubi.S4_3_2_1.rule46_nondegenerate]) (by simp)
    OSR.Rubi.S4_3_2_1.rule46_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_3_2_1.rule46_fractional_real : OSR.Rubi.S4_3_2_1.rule46.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_3_2_1.rule46_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_3_2_1.rule46, OSR.Rubi.S4_3_2_1.rule46_nondegenerate]) (by simp)
    OSR.Rubi.S4_3_2_1.rule46_nondegenerate_fractional_real

theorem OSR.Rubi.S4_3_2_1.rule46_real : OSR.Rubi.S4_3_2_1.rule46.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_3_2_1.rule46_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_3_2_1.rule46, OSR.Rubi.S4_3_2_1.rule46_nondegenerate]) (by simp)
    OSR.Rubi.S4_3_2_1.rule46_nondegenerate_real

theorem OSR.Rubi.S4_3_2_1.rule49_fractional_complex : OSR.Rubi.S4_3_2_1.rule49.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_3_2_1.rule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_3_2_1.rule49, OSR.Rubi.S4_3_2_1.rule49_nondegenerate]) (by simp)
    OSR.Rubi.S4_3_2_1.rule49_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_3_2_1.rule49_fractional_real : OSR.Rubi.S4_3_2_1.rule49.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_3_2_1.rule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_3_2_1.rule49, OSR.Rubi.S4_3_2_1.rule49_nondegenerate]) (by simp)
    OSR.Rubi.S4_3_2_1.rule49_nondegenerate_fractional_real

theorem OSR.Rubi.S4_3_2_1.rule49_real : OSR.Rubi.S4_3_2_1.rule49.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_3_2_1.rule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_3_2_1.rule49, OSR.Rubi.S4_3_2_1.rule49_nondegenerate]) (by simp)
    OSR.Rubi.S4_3_2_1.rule49_nondegenerate_real

theorem OSR.Rubi.S4_3_2_1.rule51_fractional_complex : OSR.Rubi.S4_3_2_1.rule51.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_3_2_1.rule51_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_3_2_1.rule51, OSR.Rubi.S4_3_2_1.rule51_nondegenerate]) (by simp)
    OSR.Rubi.S4_3_2_1.rule51_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_3_2_1.rule51_fractional_real : OSR.Rubi.S4_3_2_1.rule51.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_3_2_1.rule51_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_3_2_1.rule51, OSR.Rubi.S4_3_2_1.rule51_nondegenerate]) (by simp)
    OSR.Rubi.S4_3_2_1.rule51_nondegenerate_fractional_real

theorem OSR.Rubi.S4_3_2_1.rule51_real : OSR.Rubi.S4_3_2_1.rule51.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_3_2_1.rule51_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_3_2_1.rule51, OSR.Rubi.S4_3_2_1.rule51_nondegenerate]) (by simp)
    OSR.Rubi.S4_3_2_1.rule51_nondegenerate_real
