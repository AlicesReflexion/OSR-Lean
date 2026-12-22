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
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_2.Lemmas
public import OSR.Rubi.C4.S4_1_2_1.Stated
public import OSR.Rubi.C4.S4_1_2_2.Lemmas
public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Rubi.C4.S4_1_2_3.Stated
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealTrigRule
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_2_2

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
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule57_real : rule57.Holds .real := by
  apply Toolkit.replace_one_residual
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  norm_num [rule57, Defined, eval, Interp.real] at h ⊢
  refine ⟨h, ?_⟩
  obtain ⟨n, hn, _⟩ := h.1
  obtain ⟨m, hm, _⟩ := h.2
  simp only [hn, hm]
  linear_combination -((env "d" * Real.sin (env "e" + env "f" * env "x")) ^ n) *
    (env "a" + env "b" * Real.sin (env "e" + env "f" * env "x")) ^ m * circle

end

section
open OSR OSR.Calculus

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rule69_nondegenerate : CRule := { rule69 with
  id := rule69.id ++ "_nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1)), (.or (.gt (.int (-1)) (.var "n")) (.eq (.var "p") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))), (.or (.gt (.int (-1)) (.var "n")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))))] ++ [.ne (.app2 .mul (.var "a") (.var "b")) (.int 0)] }

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rule70_nondegenerate : CRule := { rule70 with
  id := rule70.id ++ "_nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1))] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem r4122c69_algebra (a b d g s c w v : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    (((w*(g*c)^2)*v)*((a+(b*s)))⁻¹) =
      ((((g^2)*((a*b))⁻¹)*((w*v)*(b+(((-1)*a)*s))))+((((g^2)*((a^2)+((-1)*(b^2))))*(((a*b)*d))⁻¹)*((w*(v*(d*s)))*((a+(b*s)))⁻¹))) := by
  simp only [mul_pow,circle]
  generalize heL : a+b*s = L at hL ⊢
  field_simp [ha, hb, hd, hL]
  subst L
  ring

theorem r4122c70_algebra (a b _d g s c w v : ℝ) (hb : b ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    (((w*(g*c)^2)*v)*((a+(b*s)))⁻¹) =
      ((((g^2)*((b^2))⁻¹)*((w*v)*(a+(((-1)*b)*s))))+((-1)*((((g^2)*((a^2)+((-1)*(b^2))))*((b^2))⁻¹)*((w*v)*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  generalize heL : a+b*s = L at hL ⊢
  field_simp [hb, hL]
  subst L
  ring

theorem r4122c73_algebra (a b d g s c w v : ℝ) (hg : g ≠ 0) (hD : a^2-b^2 ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    ((w*(v*(d*s)))*((a+(b*s)))⁻¹) =
      (((((-1)*d)*(((a^2)+((-1)*(b^2))))⁻¹)*((w*v)*(b+(((-1)*a)*s))))+((((a*b)*d)*(((g^2)*((a^2)+((-1)*(b^2)))))⁻¹)*(((w*(g*c)^2)*v)*((a+(b*s)))⁻¹))) := by
  simp only [mul_pow,circle]
  simp only [neg_one_mul, ← sub_eq_add_neg]
  generalize heL : a+b*s = L at hL ⊢
  generalize heD : a^2-b^2 = D at hD ⊢
  field_simp [hg, hD, hL]
  subst L D
  ring

theorem r4122c74_algebra (a b _d g s c w v : ℝ) (hg : g ≠ 0) (hD : a^2-b^2 ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    ((w*v)*((a+(b*s)))⁻¹) =
      (((1*(((a^2)+((-1)*(b^2))))⁻¹)*((w*v)*(a+(((-1)*b)*s))))+((-1)*(((b^2)*(((g^2)*((a^2)+((-1)*(b^2)))))⁻¹)*(((w*(g*c)^2)*v)*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  simp only [neg_one_mul, ← sub_eq_add_neg]
  generalize heL : a+b*s = L at hL ⊢
  generalize heD : a^2-b^2 = D at hD ⊢
  field_simp [hg, hD, hL]
  subst L D
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule69_nondegenerate_real : rule69_nondegenerate.Holds .real := by
  apply Toolkit.holds_of_two_constant_residuals rule69.body (rule69.integrals[0]!).2 (rule69.integrals[1]!).2 (S4.lp42ElementarySupport_coeff1 rule69.result) (S4.lp42ElementarySupport_coeff2 rule69.result) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show rule69.conditions[0]! ∈ rule69_nondegenerate.conditions by simp [rule69, rule69_nondegenerate])
  norm_num [rule69, Cond.Holds, Defined, eval, Interp.real] at guardD
  have repair := guards _ (show rule69_nondegenerate.conditions.getLast! ∈ rule69_nondegenerate.conditions by simp [rule69,rule69_nondegenerate])
  norm_num [rule69,rule69_nondegenerate, Cond.Holds, Defined, eval, Interp.real] at repair
  norm_num [rule69, rule69_nondegenerate, S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,S4.secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hbound := guards _ (show rule69.conditions[3]! ∈ rule69_nondegenerate.conditions by simp [rule69, rule69_nondegenerate])
  norm_num [rule69,Cond.Holds, Defined, eval, Interp.real, hpVal, hnVal] at hbound
  have jp : 1 < p := by exact_mod_cast hbound
  have hb := guards _ (show rule69.conditions[5]! ∈ rule69_nondegenerate.conditions by simp [rule69, rule69_nondegenerate])
  norm_num [rule69,Cond.Holds, Defined, eval, Interp.real,hnVal] at hb
  have jn : n < 0 := by
    rcases hb with hb | hb
    · have hlt : n < -1 := by exact_mod_cast hb
      omega
    · by_contra! hn0
      have hh : (0:ℝ) ≤ n := by exact_mod_cast hn0
      linarith
  have dq := nd (by omega)
  have hpShift : intValue? (env "p" + (-2:ℝ)) = some (p+(-2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep : (env "g" * Real.cos (env "e" + env "f" * t))^p = (env "g" * Real.cos (env "e" + env "f" * t))^(p+(-2))*(env "g" * Real.cos (env "e" + env "f" * t))^2 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "g" * Real.cos (env "e" + env "f" * t)) (p+(-2)) 2 (by intro hh; omega) using 1
    norm_num
  have hnShift : intValue? (env "n" + (1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep := Toolkit.real_zpow_add_natCast_of_defined (env "d" * Real.sin (env "e" + env "f" * t)) n 1 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have algebra := r4122c69_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^(p+(-2))) ((env "d" * Real.sin (env "e" + env "f" * t))^n) repair.1 repair.2 dq.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [rule69, rule69_nondegenerate, S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,S4.secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow,hp,hn,hpShift,hnShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep nStep
  and_intros <;> first | (solve | simpa only [pStep,nStep,pow_one] using identity) | (solve | tauto) | (intro h; omega)

theorem rule70_nondegenerate_real : rule70_nondegenerate.Holds .real := by
  apply neg_pair
  apply Toolkit.holds_of_two_constant_residuals rule70.body (rule70.integrals[0]!).2 (rule70.integrals[1]!).2 (S4.lp42ElementarySupport_coeff1 rule70.result) (.app2 .mul (.int (-1)) (S4.secondInner rule70.result)) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show rule70.conditions[0]! ∈ rule70_nondegenerate.conditions by simp [rule70, rule70_nondegenerate])
  norm_num [rule70, Cond.Holds, Defined, eval, Interp.real] at guardD
  have repair := guards _ (show rule70_nondegenerate.conditions.getLast! ∈ rule70_nondegenerate.conditions by simp [rule70,rule70_nondegenerate])
  norm_num [rule70,rule70_nondegenerate, Cond.Holds, Defined, eval, Interp.real] at repair
  norm_num [rule70, rule70_nondegenerate, S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,S4.secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hbound := guards _ (show rule70.conditions[3]! ∈ rule70_nondegenerate.conditions by simp [rule70, rule70_nondegenerate])
  norm_num [rule70,Cond.Holds, Defined, eval, Interp.real, hpVal, hnVal] at hbound
  have jp : 1 < p := by exact_mod_cast hbound
  have hpShift : intValue? (env "p" + (-2:ℝ)) = some (p+(-2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep : (env "g" * Real.cos (env "e" + env "f" * t))^p = (env "g" * Real.cos (env "e" + env "f" * t))^(p+(-2))*(env "g" * Real.cos (env "e" + env "f" * t))^2 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "g" * Real.cos (env "e" + env "f" * t)) (p+(-2)) 2 (by intro hh; omega) using 1
    norm_num
  have algebra := r4122c70_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^(p+(-2))) ((env "d" * Real.sin (env "e" + env "f" * t))^n) repair hl (by linarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [rule70, rule70_nondegenerate, S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,S4.secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow,hp,hn,hpShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  and_intros <;> first | (solve | simpa only [pStep,pow_one] using identity) | (solve | tauto) | (intro h; omega)

theorem rule73_real : rule73.Holds .real := by
  apply Toolkit.holds_of_two_constant_residuals rule73.body (rule73.integrals[0]!).2 (rule73.integrals[1]!).2 (S4.lp42ElementarySupport_coeff1 rule73.result) (S4.lp42ElementarySupport_coeff2 rule73.result) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show rule73.conditions[0]! ∈ rule73.conditions by simp [rule73])
  norm_num [rule73, Cond.Holds, Defined, eval, Interp.real] at guardD
  norm_num [rule73, S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,S4.secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hbound := guards _ (show rule73.conditions[3]! ∈ rule73.conditions by simp [rule73])
  norm_num [rule73,Cond.Holds, Defined, eval, Interp.real, hpVal, hnVal] at hbound
  have jp : p < -1 := by exact_mod_cast hbound
  have hb := guards _ (show rule73.conditions[4]! ∈ rule73.conditions by simp [rule73])
  norm_num [rule73,Cond.Holds, Defined, eval, Interp.real,hnVal] at hb
  have jn : 0 < n := by exact_mod_cast hb
  have gp := pd (by omega)
  have hnShift : intValue? (env "n" + (-1:ℝ)) = some (n+(-1)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep : (env "d" * Real.sin (env "e" + env "f" * t))^n = (env "d" * Real.sin (env "e" + env "f" * t))^(n+(-1))*(env "d" * Real.sin (env "e" + env "f" * t))^1 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "d" * Real.sin (env "e" + env "f" * t)) (n+(-1)) 1 (by intro hh; omega) using 1
    norm_num
  have hpShift : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep := Toolkit.real_zpow_add_natCast_of_defined (env "g" * Real.cos (env "e" + env "f" * t)) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have algebra := r4122c73_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^p) ((env "d" * Real.sin (env "e" + env "f" * t))^(n+(-1))) gp.1 (by simpa [sub_eq_add_neg] using guardD) hl (by linarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [rule73, S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,S4.secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow,hp,hn,hnShift,hpShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at nStep pStep
  and_intros <;> first | (solve | simpa only [nStep,pStep,pow_one] using identity) | (solve | tauto) | (intro h; omega)

theorem rule74_real : rule74.Holds .real := by
  apply neg_pair
  apply Toolkit.holds_of_two_constant_residuals rule74.body (rule74.integrals[0]!).2 (rule74.integrals[1]!).2 (S4.lp42ElementarySupport_coeff1 rule74.result) (.app2 .mul (.int (-1)) (S4.secondInner rule74.result)) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show rule74.conditions[0]! ∈ rule74.conditions by simp [rule74])
  norm_num [rule74, Cond.Holds, Defined, eval, Interp.real] at guardD
  norm_num [rule74, S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,S4.secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hbound := guards _ (show rule74.conditions[3]! ∈ rule74.conditions by simp [rule74])
  norm_num [rule74,Cond.Holds, Defined, eval, Interp.real, hpVal, hnVal] at hbound
  have jp : p < -1 := by exact_mod_cast hbound
  have gp := pd (by omega)
  have hpShift : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep := Toolkit.real_zpow_add_natCast_of_defined (env "g" * Real.cos (env "e" + env "f" * t)) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have algebra := r4122c74_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^p) ((env "d" * Real.sin (env "e" + env "f" * t))^n) gp.1 (by simpa [sub_eq_add_neg] using guardD) hl (by linarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [rule74, S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,S4.secondInner,Defined,eval,Interp.real,Fn.sec,-mul_inv_rev,-inv_pow,hp,hn,hpShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep
  and_intros <;> first | (solve | simpa only [pStep,pow_one] using identity) | (solve | tauto)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rule68_nondegenerate : CRule := { rule68 with
  id := rule68.id ++ "_nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1)), (.or (.ge (.int (-2)) (.var "n")) (.eq (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))))), (.or (.ge (.int (-2)) (.var "n")) (.eq (.var "p") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus

theorem r4122c68_algebra (a b d g s c w v : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) (hl : a+b*s ≠ 0) (circle : c^2=1-s^2) :
  (((w*(g*c)^2)*v)*((a+(b*s)))⁻¹) =
  (((((g^2)*(a)⁻¹)*(w*v))+((-1)*(((b*(g^2))*(((a^2)*d))⁻¹)*(w*(v*(d*s))))))+((-1)*((((g^2)*((a^2)+((-1)*(b^2))))*(((a^2)*(d^2)))⁻¹)*((w*(v*(d*s)^2))*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  generalize hL : a+b*s = L at hl ⊢
  field_simp [ha,hd,hl]
  subst L
  ring

theorem r4122c72_algebra (a b d g s c w v : ℝ) (hg : g ≠ 0) (hl : a+b*s ≠ 0) (circle : c^2=1-s^2) (hD : a^2-b^2 ≠ 0) :
  ((w*(v*(d*s)^2))*((a+(b*s)))⁻¹) =
  (((((a*(d^2))*(((a^2)+((-1)*(b^2))))⁻¹)*(w*v))+((-1)*(((b*d)*(((a^2)+((-1)*(b^2))))⁻¹)*(w*(v*(d*s))))))+((-1)*((((a^2)*(d^2))*(((g^2)*((a^2)+((-1)*(b^2)))))⁻¹)*(((w*(g*c)^2)*v)*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  simp only [neg_one_mul, ←sub_eq_add_neg]
  generalize heD : a^2-b^2 = D at hD ⊢
  generalize hL : a+b*s = L at hl ⊢
  field_simp [hg,hl,hD]
  subst L D
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule68_nondegenerate_real : rule68_nondegenerate.Holds .real := by
  apply S4_1.triple rule68.body (rule68.integrals[0]!).2 (rule68.integrals[1]!).2 (rule68.integrals[2]!).2 (S4_1.coeffs3 rule68.result).1 (S4_1.coeffs3 rule68.result).2.1 (S4_1.coeffs3 rule68.result).2.2 (by decide) (by decide) (by decide)
  intro env guards t
  dsimp only
  intro source
  have guardD := guards _ (show rule68.conditions[0]! ∈ rule68_nondegenerate.conditions by simp [rule68, rule68_nondegenerate])
  norm_num [rule68,Cond.Holds,Defined,eval,Interp.real] at guardD
  have repair := guards _ (show rule68_nondegenerate.conditions.getLast! ∈ rule68_nondegenerate.conditions by simp [rule68, rule68_nondegenerate])
  norm_num [rule68, rule68_nondegenerate,Cond.Holds,Defined,eval,Interp.real] at repair
  norm_num [rule68, rule68_nondegenerate, S4_1.coeffs3,S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hpbound := guards _ (show rule68.conditions[3]! ∈ rule68_nondegenerate.conditions by simp [rule68, rule68_nondegenerate])
  norm_num [rule68,Cond.Holds,Defined,eval,Interp.real,hpVal] at hpbound
  have jp : 1 < p := by exact_mod_cast hpbound
  have hnbound := guards _ (show rule68.conditions[4]! ∈ rule68_nondegenerate.conditions by simp [rule68, rule68_nondegenerate])
  norm_num [rule68,Cond.Holds,Defined,eval,Interp.real,hnVal] at hnbound
  have jn : n < 0 := by 
    rcases hnbound with h | h
    · have h2 : n ≤ -2 := by
        rcases h with h | h <;> first | exact le_of_lt (by exact_mod_cast h) | exact le_of_eq (by exact_mod_cast h.symm)
      omega
    · by_contra! h0
      have hh : (0:ℝ) ≤ n := by exact_mod_cast h0
      linarith
  have dq := nd jn
  have hpShift2 : intValue? (env "p" + (-2:ℝ)) = some (p+(-2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep2 : (env "g" * (Real.cos (env "e" + env "f" * t)))^p = (env "g" * (Real.cos (env "e" + env "f" * t)))^(p+(-2))*(env "g" * (Real.cos (env "e" + env "f" * t)))^2 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "g" * (Real.cos (env "e" + env "f" * t))) (p+(-2)) 2 (by intro h; omega) using 1
    norm_num
  have hnShift1 : intValue? (env "n" + (1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep1 := Toolkit.real_zpow_add_natCast_of_defined (env "d" * (Real.sin (env "e" + env "f" * t))) n 1 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have hnShift2 : intValue? (env "n" + (2:ℝ)) = some (n+(2)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep2 := Toolkit.real_zpow_add_natCast_of_defined (env "d" * (Real.sin (env "e" + env "f" * t))) n 2 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have identity := r4122c68_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * (Real.cos (env "e" + env "f" * t)))^(p+(-2))) ((env "d" * (Real.sin (env "e" + env "f" * t)))^n) repair dq.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e" + env "f" * t)])
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep2 nStep1 nStep2
  norm_num [rule68, rule68_nondegenerate, S4_1.coeffs3,S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow,hp,hn,hpShift2,hnShift1,hnShift2]
  and_intros <;> first | (solve | simpa only [pStep2,nStep1,nStep2,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto) | (intro h; omega)

theorem rule72_real : rule72.Holds .real := by
  apply S4_1.triple rule72.body (rule72.integrals[0]!).2 (rule72.integrals[1]!).2 (rule72.integrals[2]!).2 (S4_1.coeffs3 rule72.result).1 (S4_1.coeffs3 rule72.result).2.1 (S4_1.coeffs3 rule72.result).2.2 (by decide) (by decide) (by decide)
  intro env guards t
  dsimp only
  intro source
  have guardD := guards _ (show rule72.conditions[0]! ∈ rule72.conditions by simp [rule72])
  norm_num [rule72,Cond.Holds,Defined,eval,Interp.real] at guardD
  norm_num [rule72, S4_1.coeffs3,S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq _ _).1 hp
  have hnVal := (intValue?_eq _ _).1 hn
  have hpbound := guards _ (show rule72.conditions[3]! ∈ rule72.conditions by simp [rule72])
  norm_num [rule72,Cond.Holds,Defined,eval,Interp.real,hpVal] at hpbound
  have jp : p < -1 := by exact_mod_cast hpbound
  have hnbound := guards _ (show rule72.conditions[4]! ∈ rule72.conditions by simp [rule72])
  norm_num [rule72,Cond.Holds,Defined,eval,Interp.real,hnVal] at hnbound
  have jn : 1 < n := by exact_mod_cast hnbound
  have gp := pd (by omega)
  have hnShift2 : intValue? (env "n" + (-2:ℝ)) = some (n+(-2)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep2 : (env "d" * (Real.sin (env "e" + env "f" * t)))^n = (env "d" * (Real.sin (env "e" + env "f" * t)))^(n+(-2))*(env "d" * (Real.sin (env "e" + env "f" * t)))^2 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "d" * (Real.sin (env "e" + env "f" * t))) (n+(-2)) 2 (by intro h; omega) using 1
    norm_num
  have hnShift1 : intValue? (env "n" + (-1:ℝ)) = some (n+(-1)) :=
    (intValue?_eq _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep1 : (env "d" * (Real.sin (env "e" + env "f" * t)))^(n+(-1)) = (env "d" * (Real.sin (env "e" + env "f" * t)))^(n+(-2))*(env "d" * (Real.sin (env "e" + env "f" * t)))^1 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "d" * (Real.sin (env "e" + env "f" * t))) (n+(-2)) 1 (by intro h; omega) using 1
    congr 1
    omega
  have hpShift2 : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep2 := Toolkit.real_zpow_add_natCast_of_defined (env "g" * (Real.cos (env "e" + env "f" * t))) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have identity := r4122c72_algebra (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * (Real.cos (env "e" + env "f" * t)))^p) ((env "d" * (Real.sin (env "e" + env "f" * t)))^(n+(-2))) gp.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e" + env "f" * t)]) (by simpa [sub_eq_add_neg] using guardD)
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at nStep2 nStep1 pStep2
  norm_num [rule72, S4_1.coeffs3,S4.lp42ElementarySupport_coeff1,S4.lp42ElementarySupport_coeff2,Toolkit.lp42ElementarySupport_leftFactor,Defined,eval,Interp.real,-mul_inv_rev,-inv_pow,hp,hn,hnShift2,hnShift1,hpShift2]
  and_intros <;> first | (solve | simpa only [nStep2,nStep1,pStep2,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto) | (intro h; omega)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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
open OSR OSR.Calculus

/-- `rubi4122r63` with the conditions `b ≠ 0` and `f ≠ 0`. -/
def rule64_nondegenerate : CRule :=
  { rule64 with
    id := rule64.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .mul (.int 2) (.var "n"))),
    .ge (.var "m") (.int (-1)),
    .ge (.var "n") (.int (-1)),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 4)) (.int 0)] ++ [.ne (.var "b") (.int 0), .ne
      (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #63: rewriting as another integral. -/
theorem rubi4122r63Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule64_nondegenerate.conditions
      rule64_nondegenerate.body
        rule64_nondegenerate.result
      rule64_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule64_nondegenerate, rule64, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, -, -, -, -, -, -, hn2, hn3, hn4, hn5⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d * I.sin (e + f * v)) hd1.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hd2.self_of_nhds (((chain (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_add (((((chain (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d * I.sin (e + f * v)) hd3.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hd2.self_of_nhds (((chain (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.sin (e + f * t)) (n + 1) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * I.sin (e + f * t)) (n + 2) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (d * I.sin (e + f * t)) (n + 2) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (d * I.sin (e + f * t)) n = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 3 = w2 at *
  generalize hw3 : m + n + 4 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rule64_nondegenerate_fractional_real : rule64_nondegenerate.HoldsF .real
  :=
  rubi4122r63Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule64_nondegenerate_fractional_complex : rule64_nondegenerate.HoldsF
  .complex :=
  rubi4122r63Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi4122r62` with the conditions `a ≠ 0`, `f ≠ 0` and `b ≠ 0`. -/
def rule63_nondegenerate : CRule :=
  { rule63 with
    id := rule63.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .mul (.int 2) (.var "n"))),
    .ge (.var "m") (.int (-1)),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 4)) (.int 0)] ++ [.ne (.var "a") (.int 0), .ne
      (.var "f") (.int 0), .ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #62: raising `n` by 1. -/
theorem rubi4122r62Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule63_nondegenerate.conditions
      rule63_nondegenerate.body
        rule63_nondegenerate.result
      rule63_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule63_nondegenerate, rule63, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, -, -, -, -, -, hl1, hn2, hn3, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v)) hd2.self_of_nhds
    (((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d * I.sin (e + f * v)) hd1.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (((((chain (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v)) hd2.self_of_nhds
    (((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d * I.sin (e + f * v)) hd3.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.sin (e + f * t)) (n + 1) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * I.sin (e + f * t)) (n + 2) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (d * I.sin (e + f * t)) (n + 2) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (d * I.sin (e + f * t)) n = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 4 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rule63_nondegenerate_fractional_real : rule63_nondegenerate.HoldsF .real
  :=
  rubi4122r62Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule63_nondegenerate_fractional_complex : rule63_nondegenerate.HoldsF
  .complex :=
  rubi4122r62Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_2_1.rule15
  _root_.OSR.Rubi.S4_1_2_1.rule50
  _root_.OSR.Rubi.S4_1_2_2.rule47
  _root_.OSR.Rubi.S4_1_2_2.rule86
  _root_.OSR.Rubi.S4_1_2_1.rule27
  _root_.OSR.Rubi.S4_1_2_2.rule28
  _root_.OSR.Rubi.S4_1_2_2.rule35
  _root_.OSR.Rubi.S4_1_2_2.rule38
  _root_.OSR.Rubi.S4_1_2_2.rule46
  _root_.OSR.Rubi.S4_1_2_2.rule48
  _root_.OSR.Rubi.S4_1_2_2.rule6
  _root_.OSR.Rubi.S4_1_2_1.rule16
  _root_.OSR.Rubi.S4_1_2_1.rule17
  _root_.OSR.Rubi.S4_1_2_1.rule23
  _root_.OSR.Rubi.S4_1_2_1.rule25_listRule25
  _root_.OSR.Rubi.S4_1_2_1.rule56
  _root_.OSR.Rubi.S4_1_2_1.rule57_listRule57
  _root_.OSR.Rubi.S4_1_2_1.rule92_listRule89
  _root_.OSR.Rubi.S4_1_2_1.rule9
  _root_.OSR.Rubi.S4_1_2_1.rule93_listRule90
  _root_.OSR.Rubi.S4_1_2_2.rule25
  _root_.OSR.Rubi.S4_1_2_2.rule33
  _root_.OSR.Rubi.S4_1_2_2.rule34
  _root_.OSR.Rubi.S4_1_2_2.rule39_listRule39
  _root_.OSR.Rubi.S4_1_2_2.rule81
  _root_.OSR.Rubi.S4_1_2_2.rule16
  _root_.OSR.Rubi.S4_1_2_2.rule23
  _root_.OSR.Rubi.S4_1_2_1.rule28
  _root_.OSR.Rubi.S4_1_2_1.rule58
  _root_.OSR.Rubi.S4_1_2_2.rule26_listRule26
  _root_.OSR.Rubi.S4_1_2_2.rule45_listRule45
  _root_.OSR.Rubi.S4_1_2_1.rule18
  _root_.OSR.Rubi.S4_1_2_1.rule26
  _root_.OSR.Rubi.S4_1_2_1.rule29
  _root_.OSR.Rubi.S4_1_2_1.rule30
  _root_.OSR.Rubi.S4_1_2_1.rule60
  _root_.OSR.Rubi.S4_1_2_2.rule1
  _root_.OSR.Rubi.S4_1_2_2.rule69
  _root_.OSR.Rubi.S4_1_2_2.rule70
  _root_.OSR.Rubi.S4_1_2_2.rule79
  _root_.OSR.Rubi.S4_1_2_2.rule80
  _root_.OSR.Rubi.S4_1_2_2.rule68
  _root_.OSR.Rubi.S4_1_2_3.rule29
  _root_.OSR.Rubi.S4_1_2_1.rule45
  _root_.OSR.Rubi.S4_1_2_1.rule46
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #57: rewriting as another integral. -/
theorem r4122c57_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule57.conditions rule57.body
      rule57.result rule57.integrals := by
  intro env hcs t hF
  simp [rule57, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, -, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : d * sn = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hb10 hb20
  grind

theorem rule57_fractional_real : rule57.HoldsF .real :=
  r4122c57_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule57_fractional_complex : rule57.HoldsF .complex :=
  r4122c57_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.2 #68: splitting into three integrals. -/
theorem r4122c68Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule68_nondegenerate.conditions
      rule68_nondegenerate.body
      rule68_nondegenerate.result rule68_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule68_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, -, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hn2 hg1 hg2 hg3 hb10 hb20 hb30 hl1
  grind

theorem rule68_nondegenerate_fractional_real : rule68_nondegenerate.HoldsF .real :=
  r4122c68Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule68_nondegenerate_fractional_complex : rule68_nondegenerate.HoldsF .complex :=
  r4122c68Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.2.2 #69: splitting into two integrals. -/
theorem r4122c69Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule69_nondegenerate.conditions
      rule69_nondegenerate.body
      rule69_nondegenerate.result rule69_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule69_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hn2 hn3 hg1 hb10 hb20 hb30 hl1
  grind

theorem rule69_nondegenerate_fractional_real : rule69_nondegenerate.HoldsF .real :=
  r4122c69Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule69_nondegenerate_fractional_complex : rule69_nondegenerate.HoldsF .complex :=
  r4122c69Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.2.2 #70: splitting into two integrals. -/
theorem r4122c70Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule70_nondegenerate.conditions
      rule70_nondegenerate.body
      rule70_nondegenerate.result rule70_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule70_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hn2 hg1 hb10 hb20 hb30 hl1
  grind

theorem rule70_nondegenerate_fractional_real : rule70_nondegenerate.HoldsF .real :=
  r4122c70Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule70_nondegenerate_fractional_complex : rule70_nondegenerate.HoldsF .complex :=
  r4122c70Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.2.2 #72: splitting into three integrals. -/
theorem r4122c72_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule72.conditions rule72.body
      rule72.result rule72.integrals := by
  intro env hcs t hF
  simp [rule72, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, hl2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬g ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb20, K.pow_add_neg_one _ hb20, K.pow_add_two _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hg1 hg2 hb10 hb20 hb30 hl1 hl2
  grind

theorem rule72_fractional_real : rule72.HoldsF .real :=
  r4122c72_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule72_fractional_complex : rule72.HoldsF .complex :=
  r4122c72_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.2.2 #73: splitting into two integrals. -/
theorem r4122c73_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule73.conditions rule73.body
      rule73.result rule73.integrals := by
  intro env hcs t hF
  simp [rule73, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬g ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_two _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hg1 hg2 hb10 hb20 hb30 hl1
  grind

theorem rule73_fractional_real : rule73.HoldsF .real :=
  r4122c73_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule73_fractional_complex : rule73.HoldsF .complex :=
  r4122c73_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.2.2 #74: splitting into two integrals. -/
theorem r4122c74_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule74.conditions rule74.body
      rule74.result rule74.integrals := by
  intro env hcs t hF
  simp [rule74, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_of_closed_neg_one hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬g ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_two _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hg1 hg2 hb10 hb20 hb30 hl1
  grind

theorem rule74_fractional_real : rule74.HoldsF .real :=
  r4122c74_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule74_fractional_complex : rule74.HoldsF .complex :=
  r4122c74_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule51_fractional_real : CRule.HoldsF rule51 .real :=
  trig_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have ha₀ : env "a" ≠ 0 := value_ne_zero (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hp : ∃ k : ℤ, env "p" * 2⁻¹ = k := by
      simpa [evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
        (List.mem_of_getElem? (i := 1) rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.not_int (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    refine ⟨fun σ => (env "a" ^ (env "p" + -1 * 2) * env "f" * env "a")⁻¹ * σ, fun v => Real.sin
      (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rule51, TrigPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1.elim (fun h => h.ne') fun h => h.1
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.pos_of_not_int hm
      hF.2
    obtain ⟨ha, x₂, x₃⟩ := RealRule.sum_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_pair x₁ x₃
    have p₁ : |env "a" * Real.cos (env "e" + env "f" * v)| ^ env "p" = env "a" ^ env "p" * |Real.cos
      (env "e" + env "f" * v)| ^ env "p" := by
      rw [x₄, Real.mul_rpow ha.le (abs_nonneg _)]
    have p₂ := (Real.rpow_pos_of_pos ha (env "p")).ne'
    have p₃ : env "a" ^ (env "p" + -1 * 2) = env "a" ^ env "p" * (env "a" ^ 2)⁻¹ := by
      rw [neg_one_mul, ← sub_eq_add_neg, Real.rpow_sub ha, Real.rpow_two, div_eq_mul_inv]
    have k₀ := (Real.rpow_pos_of_pos hc' (env "p")).ne'
    rw [s₀, show env "m" + env "p" * 2⁻¹ + -1 * 2⁻¹ = env "m" + (env "p" + -1) * 2⁻¹ by ring, show
      env "p" * 2⁻¹ + -1 * 2⁻¹ = (env "p" + -1) * 2⁻¹ by ring]
    refine ⟨hc, fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide), hE "p" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_assoc (env "a" ^ (env "p" + -1 * 2) * env "f"), t, p₃]
      generalize env "a" ^ env "p" = Q at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · rw [RealRule.rpow_even hp, p₃, mul_assoc ((env "d" * Real.sin (env "e" + env "f" * v)) ^ env
      "n"), RealRule.rpow_shift x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -(M * T) * s₂

theorem rule53_fractional_real : CRule.HoldsF rule53 .real :=
  trig_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hg₀ : env "g" ≠ 0 := value_ne_zero (e := .var "g") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have ha₀ : env "a" ≠ 0 := value_ne_zero (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hm : ∃ k : ℤ, env "m" = k := RealRule.int (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => env "a" ^ env "m" * env "g" * (env "g" * σ) ^ (env "p" + -1) * (env "f")⁻¹, fun
      v => Real.sin (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rule53, TrigPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := right_ne_zero_of_mul (hF.1.1.elim (fun h =>
      h.ne') fun h => h.1)
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    obtain ⟨u₁, u₂, u₃⟩ := RealRule.unit_pos hc hsc
    have r := RealRule.sqrt_pair u₁ u₃
    have r₀ : √(1 + Real.sin (env "e" + env "f" * v)) * √(1 + -1 * Real.sin (env "e" + env "f" * v))
      ≠ 0 := r ▸ hc'.ne'
    obtain ⟨w₁, w₂, w₃⟩ := RealRule.ratio_pos hc hsc ha₀ hq
    have t₁ := Real.sqrt_pos.2 w₁
    have t₂ := Real.sqrt_pos.2 w₂
    have t := RealRule.sqrt_pair w₁ w₃
    have t₃ := Real.mul_self_sqrt w₁.le
    obtain ⟨q₀, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := RealRule.signed hg₀ hc s₁ s₃ hF.1.1
    have eX : env "a" + env "b" * Real.sin (env "e" + env "f" * v) = env "a" * (1 + env "b" * (env
      "a")⁻¹ * Real.sin (env "e" + env "f" * v)) := by field_simp
    have a₁ : 0 < env "a" ∨ env "a" ≠ 0 ∧ ∃ k : ℤ, env "m" = k := .inr ⟨ha₀, hm⟩
    have a₂ := RealRule.rpow_ne (.inl hm) ha₀
    rw [s₀]
    refine ⟨hc, fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by
      decide), hE "g" (by decide) (by decide), hE "m" (by decide) (by decide), hE "p" (by decide)
      (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [q₂, q₄, mul_assoc (env "f"), RealRule.rpow_half_sub_one u₁ u₂ hc u₃]
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "m" = N at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      field_simp
    · rw [q₀, q₄, eX, RealRule.mul_int hm, mul_assoc ((env "d" * Real.sin (env "e" + env "f" * v)) ^
      env "n"), RealRule.rpow_shift w₁ w₂ hc w₃]
      generalize (env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "m" = N at *
      generalize (1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      skip

theorem rule54_fractional_real : CRule.HoldsF rule54 .real :=
  trig_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hg₀ : env "g" ≠ 0 := value_ne_zero (e := .var "g") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have ha₀ : env "a" ≠ 0 := value_ne_zero (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.not_int (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => env "g" * (env "g" * σ) ^ (env "p" + -1) * (env "f" * (env "a" ^ env "p" * (env
      "a")⁻¹))⁻¹, fun v => Real.sin (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rule54, TrigPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := right_ne_zero_of_mul (hF.1.1.elim (fun h =>
      h.ne') fun h => h.1)
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.pos_of_not_int hm
      hF.2
    obtain ⟨ha, x₂, x₃⟩ := RealRule.sum_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_pair x₁ x₃
    obtain ⟨q₀, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := RealRule.signed hg₀ hc s₁ s₃ hF.1.1
    have p₁ : |env "a" * Real.cos (env "e" + env "f" * v)| ^ env "p" = env "a" ^ env "p" * |Real.cos
      (env "e" + env "f" * v)| ^ env "p" := by
      rw [x₄, Real.mul_rpow ha.le (abs_nonneg _)]
    have p₂ := (Real.rpow_pos_of_pos ha (env "p")).ne'
    rw [s₀]
    refine ⟨hc, fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide), hE "g" (by decide) (by decide), hE "p" (by decide)
      (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [q₂, q₄, mul_assoc (env "f"), RealRule.rpow_half_sub_one x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      field_simp
    · rw [q₀, q₄, mul_assoc ((env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n"),
      RealRule.rpow_shift x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      skip

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule55_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule55.conditions rule55.body rule55.result rule55.integrals := by
  refine L.reduction (derivative% rule55) rfl (by decide) fun env hc x hF => ?_
  simp only [rule55, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "d" = d at *
  obtain ⟨H1, Ho1, hq1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = ((-1) * 2 * p - 1) / 2 := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hn1 := L.of_root_ne H10 H11
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 1) / 2) + 1) (r :=
      P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2) * (a + b * I.sin
      (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 1) / 2) + 1 + -1)
      (r := P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 2) (r := P.pow (g * I.cos
      (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : 2 * p - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn3 : a * d * f * ((((-1) * 2 * p - 1) / 2) + 1) ≠ 0 := by
    rw [show a * d * f * ((((-1) * 2 * p - 1) / 2) + 1) = (-1 / 2) * a * d * f * (2 * p - 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H7)) (H3)) (hn2)
  have hn4 : 2 * a * ((((-1) * 2 * p - 1) / 2) + 1) ≠ 0 := by
    rw [show 2 * a * ((((-1) * 2 * p - 1) / 2) + 1) = (-1) * a * (2 * p - 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn2)
  refine ⟨⟨⟨hp5.1, hp2.1⟩, H10, H11⟩, ⟨⟨⟨⟨⟨hp1.1, H10⟩, hp2.1⟩, hn3⟩, hn4⟩, fun _ => hn1⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * d * p * I.sin (e + f * x) - a * d * I.sin
      (e + f * x) - a * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * p * I.sin
      (e + f * x) * I.root (d * I.sin (e + f * x)) 2 ^ 2 - 2 * b * I.sin (e + f * x) * I.root
      (d * I.sin (e + f * x)) 2 ^ 2))) / (a * d * I.sin (e + f * x) * I.root (d * I.sin
      (e + f * x)) 2 * (2 * p - 1) * I.cos (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * p * I.sin (e + f * x) ^ 2 - a * I.sin
      (e + f * x) ^ 2 - a + 2 * b * p * I.sin (e + f * x) - 2 * b * I.sin (e + f * x)))) /
      (a * d * I.sin (e + f * x) * I.root (d * I.sin (e + f * x)) 2 * (2 * p - 1) * I.cos
      (e + f * x) ^ 2)) hs1 ?_
  have hn5 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination g * h)
  have hn6 : I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination d * h)
  have hn7 : (((-1) * 2 * p - 1) / 2) + 1 ≠ 0 := by
    rw [show (((-1) * 2 * p - 1) / 2) + 1 = (-1 / 2) * (2 * p - 1) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  rw [show 2 * p - 1 = -2 * ((((-1) * 2 * p - 1) / 2) + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) p = X3 at *
  generalize P.pow (a + b * X1) (((-1) * 2 * p - 1) / 2) = X4 at *
  generalize I.root (d * X1) 2 = X5 at *
  generalize eD1 : (((-1) * 2 * p - 1) / 2) + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule55_fractional_real : rule55.HoldsF .real := rule55_reduction Laws.real .real

theorem rule55_fractional_complex : rule55.HoldsF .complex := rule55_reduction Laws.complex .complex

theorem rule56_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule56.conditions rule56.body rule56.result rule56.integrals := by
  refine L.reduction (derivative% rule56) rfl (by decide) fun env hc x hF => ?_
  simp only [rule56, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "d" = d at *
  obtain ⟨H1, Hg1, hq1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = ((-1) * 2 * p - 3) / 2 := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hn1 := L.of_root_ne H10 H11
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 3) / 2) + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1
      (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := g * I.cos (e + f * x)) (e := p + 2) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x)) ^ 2) 1 2 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 3) / 2) + -1 * 1)
      (r := P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * (a + b * I.sin
      (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination (-2) * h)
  have hn3 : d * f * g * (2 * (((-1) * 2 * p - 3) / 2) + 1) ≠ 0 := by
    rw [show d * f * g * (2 * (((-1) * 2 * p - 3) / 2) + 1) = (-2) * d * f * g * (p + 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H3)) (H2)) (hn2)
  have hn4 : g ^ 2 * (2 * (((-1) * 2 * p - 3) / 2) + 1) ≠ 0 := by
    rw [show g ^ 2 * (2 * (((-1) * 2 * p - 3) / 2) + 1) = (-2) * (p + 1) * g ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hp4.1, hp5.1⟩, H10, H11⟩, ⟨⟨⟨⟨⟨hp1.1, H10⟩, H9⟩, hn3⟩, hn4⟩, fun _ => hn1⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * d * p * I.sin (e + f * x) + 3 * a * d * I.sin
      (e + f * x) - a * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * p * I.sin
      (e + f * x) * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * I.sin (e + f * x) * I.root
      (d * I.sin (e + f * x)) 2 ^ 2)) / (2 * d * I.sin (e + f * x) * I.root (d * I.sin
      (e + f * x)) 2 * (p + 1) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * p * I.sin (e + f * x) ^ 2 + 3 * a * I.sin
      (e + f * x) ^ 2 - a + 2 * b * p * I.sin (e + f * x) + 2 * b * I.sin (e + f * x))) /
      (2 * d * I.sin (e + f * x) * I.root (d * I.sin (e + f * x)) 2 * (p + 1) * (a + b * I.sin
      (e + f * x)))) hs1 ?_
  have hn5 : I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination d * h)
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn6 : 2 * (((-1) * 2 * p - 3) / 2) + 1 ≠ 0 := by
    rw [show 2 * (((-1) * 2 * p - 3) / 2) + 1 = (-2) * (p + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  rw [show p + 1 = (-1 / 2) * (2 * (((-1) * 2 * p - 3) / 2) + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) p = X3 at *
  generalize P.pow (a + b * X1) (((-1) * 2 * p - 3) / 2) = X4 at *
  generalize I.root (d * X1) 2 = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * (((-1) * 2 * p - 3) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule56_fractional_real : rule56.HoldsF .real := rule56_reduction Laws.real .real

theorem rule56_fractional_complex : rule56.HoldsF .complex := rule56_reduction Laws.complex .complex

theorem rule59_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule59.conditions rule59.body rule59.result rule59.integrals := by
  refine L.reduction (derivative% rule59) rfl (by decide) fun env hc x hF => ?_
  simp only [rule59, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨H1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, Ho1, Ho2, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 2) (r := P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x)) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (d * I.sin (e + f * x)) ((k2 : 𝕜) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 2 + -1) (r := P.pow
      (d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : (k2 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * d * f * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a * d * f * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * a * d * f * ((k2 : 𝕜) + 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H3)) (H2)) (hn1)
  have hn3 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : a ^ 2 * b * d ^ 2 * f * ((k2 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a ^ 2 * b * d ^ 2 * f * ((k2 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + 1) = (1 / 4) *
        ((k2 : 𝕜) + 2) * b * f * a ^ 2 * d ^ 2 * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (hn1)) (H5)) (H2)) (pow_ne_zero _ H4)) (pow_ne_zero _ H3)) (hn3)
  have hn5 : a ^ 2 * b * d * ((k2 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a ^ 2 * b * d * ((k2 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + 1) = (1 / 4) *
        ((k2 : 𝕜) + 2) * b * d * a ^ 2 * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H5)) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨hp1.1, hp2.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, ⟨hp3.1, hp2.1⟩, hn4⟩, hn5⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (a ^ 3 * I.sin (e + f * x) * (k2 : 𝕜) ^ 2 + 6 * a ^ 3 * I.sin
      (e + f * x) * (k2 : 𝕜) + 8 * a ^ 3 * I.sin (e + f * x) + a ^ 2 * b * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) * (k2 : 𝕜) + 2 * a ^ 2 * b * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) + 2 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * (k2 : 𝕜) + 4 * a ^ 2 * b * I.cos
      (e + f * x) ^ 2 + a ^ 2 * b * I.sin (e + f * x) ^ 2 * (k2 : 𝕜) ^ 2 + 6 * a ^ 2 * b * I.sin
      (e + f * x) ^ 2 * (k2 : 𝕜) + 8 * a ^ 2 * b * I.sin (e + f * x) ^ 2 - a * b ^ 2 * I.sin
      (e + f * x) * (k1 : 𝕜) ^ 2 - 2 * a * b ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) *
      (k2 : 𝕜) - 10 * a * b ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) - a * b ^ 2 * I.sin (e + f * x) *
      (k2 : 𝕜) ^ 2 - 10 * a * b ^ 2 * I.sin (e + f * x) * (k2 : 𝕜) - 24 * a * b ^ 2 * I.sin
      (e + f * x) - b ^ 3 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 - 2 * b ^ 3 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) * (k2 : 𝕜) - 10 * b ^ 3 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) - b ^ 3 * I.sin (e + f * x) ^ 2 * (k2 : 𝕜) ^ 2 - 10 * b ^ 3 * I.sin
      (e + f * x) ^ 2 * (k2 : 𝕜) - 24 * b ^ 3 * I.sin (e + f * x) ^ 2))) / (b * ((k1 : 𝕜) + 2) *
      ((k2 : 𝕜) + 2) * a ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn6 : (k2 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k2 : 𝕜) / 2 + 1 = (1 / 2) * ((k2 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  have hn7 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn3)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  rw [show (k2 : 𝕜) + 2 = 2 * ((k2 : 𝕜) / 2 + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k2 : 𝕜) / 2) = X2 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k2 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule59_fractional_real : rule59.HoldsF .real := rule59_reduction Laws.real .real

theorem rule59_fractional_complex : rule59.HoldsF .complex := rule59_reduction Laws.complex .complex

theorem rule61_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule61.conditions rule61.body rule61.result rule61.integrals := by
  refine L.reduction (derivative% rule61) rfl (by decide) fun env hc x hF => ?_
  simp only [rule61, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨H1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, Ho1, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 2) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x)) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (d * I.sin (e + f * x)) ((k2 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 2 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b ^ 2 * d * f * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a * b ^ 2 * d * f * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * a * d * f *
        ((k1 : 𝕜) + 2) * b ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H4))
        (H3)) (hn1)) (pow_ne_zero _ H7)
  have hn3 : (k1 : 𝕜) + (k2 : 𝕜) + 8 ≠ 0 := fun h => H2 (by linear_combination (1 / 2) * h)
  have hn4 : a * b ^ 2 * ((k1 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 4) ≠ 0 := by
    rw [show a * b ^ 2 * ((k1 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 4) =
        (1 / 4) * a * b ^ 2 * ((k1 : 𝕜) + (k2 : 𝕜) + 8) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6))
        (pow_ne_zero _ H7)) (hn3)) (hn1)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, ⟨hp3.1, hp2.1⟩, mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (H7)) (H4)) (H3)) (H2)⟩, hn4⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (a ^ 3 * (k2 : 𝕜) ^ 2 + 8 * a ^ 3 *
      (k2 : 𝕜) + 12 * a ^ 3 + 2 * a ^ 2 * b * I.sin (e + f * x) * (k1 : 𝕜) + a ^ 2 * b * I.sin
      (e + f * x) * (k2 : 𝕜) ^ 2 + 8 * a ^ 2 * b * I.sin (e + f * x) *
      (k2 : 𝕜) + 16 * a ^ 2 * b * I.sin (e + f * x) - a * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - a * b ^ 2 * I.cos (e + f * x) ^ 2 * (k1 : 𝕜) *
      (k2 : 𝕜) - 10 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * (k1 : 𝕜) - 2 * a * b ^ 2 * I.cos
      (e + f * x) ^ 2 * (k2 : 𝕜) - 16 * a * b ^ 2 * I.cos (e + f * x) ^ 2 + 2 * a * b ^ 2 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) + 4 * a * b ^ 2 * I.sin (e + f * x) ^ 2 - a * b ^ 2 *
      (k1 : 𝕜) ^ 2 - 2 * a * b ^ 2 * (k1 : 𝕜) * (k2 : 𝕜) - 12 * a * b ^ 2 * (k1 : 𝕜) - a * b ^ 2 *
      (k2 : 𝕜) ^ 2 - 12 * a * b ^ 2 * (k2 : 𝕜) - 32 * a * b ^ 2 - b ^ 3 * I.sin (e + f * x) *
      (k1 : 𝕜) ^ 2 - 2 * b ^ 3 * I.sin (e + f * x) * (k1 : 𝕜) * (k2 : 𝕜) - 12 * b ^ 3 * I.sin
      (e + f * x) * (k1 : 𝕜) - b ^ 3 * I.sin (e + f * x) * (k2 : 𝕜) ^ 2 - 12 * b ^ 3 * I.sin
      (e + f * x) * (k2 : 𝕜) - 32 * b ^ 3 * I.sin (e + f * x))) / (a * ((k1 : 𝕜) + 2) * b ^ 2 *
      ((k1 : 𝕜) + (k2 : 𝕜) + 8))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn5 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  rw [show (k1 : 𝕜) + (k2 : 𝕜) + 8 = 2 * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 4) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k2 : 𝕜) / 2) = X2 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 4 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule61_fractional_real : rule61.HoldsF .real := rule61_reduction Laws.real .real

theorem rule61_fractional_complex : rule61.HoldsF .complex := rule61_reduction Laws.complex .complex

end

end OSR.Rubi.S4_1_2_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_2_2.rule68_fractional_complex : OSR.Rubi.S4_1_2_2.rule68.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_2.rule68_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_2.rule68, OSR.Rubi.S4_1_2_2.rule68_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_2.rule68_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_2.rule68_fractional_real : OSR.Rubi.S4_1_2_2.rule68.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_2.rule68_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_2.rule68, OSR.Rubi.S4_1_2_2.rule68_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_2.rule68_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_2.rule68_real : OSR.Rubi.S4_1_2_2.rule68.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_2.rule68_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_2.rule68, OSR.Rubi.S4_1_2_2.rule68_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_2.rule68_nondegenerate_real

theorem OSR.Rubi.S4_1_2_2.rule69_fractional_complex : OSR.Rubi.S4_1_2_2.rule69.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_2.rule69_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "b")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_2.rule69, OSR.Rubi.S4_1_2_2.rule69_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_2.rule69])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_2.rule69])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_2_2.rule69])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_2_2.rule69_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_2.rule69_fractional_real : OSR.Rubi.S4_1_2_2.rule69.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_2.rule69_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "b")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_2.rule69, OSR.Rubi.S4_1_2_2.rule69_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_2.rule69])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_2.rule69])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_2_2.rule69])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_2_2.rule69_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_2.rule69_real : OSR.Rubi.S4_1_2_2.rule69.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_2.rule69_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "b")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_2.rule69, OSR.Rubi.S4_1_2_2.rule69_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_2.rule69])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_2.rule69])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_2_2.rule69])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_2_2.rule69_nondegenerate_real

theorem OSR.Rubi.S4_1_2_2.rule70_fractional_complex : OSR.Rubi.S4_1_2_2.rule70.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_2.rule70_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_2.rule70, OSR.Rubi.S4_1_2_2.rule70_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_2.rule70_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_2.rule70_fractional_real : OSR.Rubi.S4_1_2_2.rule70.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_2.rule70_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_2.rule70, OSR.Rubi.S4_1_2_2.rule70_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_2.rule70_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_2.rule70_real : OSR.Rubi.S4_1_2_2.rule70.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_2.rule70_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_2.rule70, OSR.Rubi.S4_1_2_2.rule70_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_2.rule70_nondegenerate_real

theorem OSR.Rubi.S4_1_2_2.rule63_fractional_complex : OSR.Rubi.S4_1_2_2.rule63.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_2.rule63_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_2.rule63, OSR.Rubi.S4_1_2_2.rule63_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_2.rule63_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_2.rule63_fractional_real : OSR.Rubi.S4_1_2_2.rule63.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_2.rule63_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_2.rule63, OSR.Rubi.S4_1_2_2.rule63_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_2.rule63_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_2.rule64_fractional_complex : OSR.Rubi.S4_1_2_2.rule64.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_2.rule64_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_2.rule64, OSR.Rubi.S4_1_2_2.rule64_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_2.rule64_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_2.rule64_fractional_real : OSR.Rubi.S4_1_2_2.rule64.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_2.rule64_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_2.rule64, OSR.Rubi.S4_1_2_2.rule64_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_2.rule64_nondegenerate_fractional_real
