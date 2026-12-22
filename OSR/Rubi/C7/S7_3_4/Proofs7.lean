module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_4

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem cothWeightedLogParts_parameters (env : String → ℝ) (gs : ∀ g∈rule155.conditions,g.Holds .real env) :
    ∃ j : ℤ, j<0 ∧ env "m"=2*(j:ℝ) := by
  have gi := gs _ (show rule155.conditions[0]! ∈ rule155.conditions by simp [rule155])
  have gl := gs _ (show rule155.conditions[1]! ∈ rule155.conditions by simp [rule155])
  norm_num [rule155,Defined,eval,Interp.real,Cond.Holds] at gi gl
  obtain ⟨j,h⟩ := gi
  have e := (intValue?_eq _ _).1 h
  exact ⟨j,by exact_mod_cast (show (j:ℝ)<0 by rwa [← e]),by linarith⟩

theorem rule155_real : rule155.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule155.conditions rule155.body rule155.result rule155.integrals
  intro env gs t source
  obtain ⟨j,hj,ej⟩ := cothWeightedLogParts_parameters env gs
  let m := 2*j
  have em : env "m"=(m:ℝ) := by simpa [m] using ej
  have hm := (intValue?_eq _ m).2 em
  have h1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have h2 : intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have denM : env "m"+1 ≠ 0 := by
    have e : (j:ℝ)≤ -1 := by exact_mod_cast (show j≤ -1 by omega)
    linarith
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule155.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rule155,Defined,eval,Interp.real,hm,h1,h2,denM] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Toolkit.lp43HyperKernels_coth_deriv line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have gp (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) rule155.body) : 0<env "f"+env "g"*z^2 := by
    norm_num [rule155,Defined,eval,Interp.real,hm,h1,h2,denM] at hz;tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    have lz := (gp z h).ne'
    simp only [rule155, List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rule155,Defined,eval,Interp.real,hm,h1,h2,denM,hz,lz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rule155,Defined,eval,Interp.real,recEnv,hm,h1,h2,denM,hz,dz] at h ⊢; grind
  · have s1 := slopes _ (show rule155.integrals[0]! ∈ rule155.integrals by simp [rule155])
    have s2 := slopes _ (show rule155.integrals[1]! ∈ rule155.integrals by simp [rule155])
    norm_num [rule155,Defined,eval,Interp.real,recEnv,hm,h1,h2,denM] at s1 s2 ⊢
    have l0 := (gp t source.self_of_nhds).ne'
    have lg := ((Real.hasDerivAt_log l0).comp t (((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f")))
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have lSlope := (lg.const_mul (env "e")).const_add (env "d")
    have dw : HasDerivAt (fun z : ℝ => z^(m+1)) ((env "m"+1)*t^m) t := by
      convert hasDerivAt_zpow (m+1) t (Or.inl ht) using 1
      rw [em];push_cast;simp
    have ans := ((((dw.mul lSlope).mul aSlope).mul_const (env "m"+1)⁻¹).add (s1.const_mul (2*env "e"*env "g"*(env "m"+1)⁻¹)).neg).add (s2.const_mul (-env "b"*env "c"*(env "m"+1)⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq]
      simp only [pow_one,div_eq_mul_inv]
      rw [show m+2=(m+1)+1 by ring,zpow_add_one₀ ht (m+1),zpow_add_one₀ ht m]
      generalize t^m = P
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log (env "f"+env "g"*t^2) = B
      field_simp [l0,den,denM]; ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule161_real : rule161.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule161.conditions rule161.body rule161.result rule161.integrals
  intro env gs t source
  have gE := gs _ (show rule161.conditions[0]! ∈ rule161.conditions by simp [rule161])
  norm_num [rule161,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "g"=-((env "c")^2*env "f") := by linarith
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule161.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rule161,Defined,eval,Interp.real] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Toolkit.lp43HyperKernels_coth_deriv line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have gp (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) rule161.body) : 0<env "f"+env "g"*z^2 := by
    norm_num [rule161,Defined,eval,Interp.real] at hz;tauto
  have pos := gp t source.self_of_nhds
  have hf : (env "f")≠0 := by intro y;simp [EE,y] at pos
  have hg : (env "g")≠0 := by rw [EE];exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hc) hf))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rule161,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rule161,Defined,eval,Interp.real,hf,hg,hc,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rule161,Defined,eval,Interp.real,recEnv,hf,hg,hc,hz,dz] at h ⊢; grind
  · have s1 := slopes _ (show rule161.integrals[0]! ∈ rule161.integrals by simp [rule161])
    have s2 := slopes _ (show rule161.integrals[1]! ∈ rule161.integrals by simp [rule161])
    norm_num [rule161,Defined,eval,Interp.real,recEnv] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f"))
    have lg := (Real.hasDerivAt_log pos.ne').comp t qSlope
    have lSlope := (lg.const_mul (env "e")).const_add (env "d")
    have sqA := (hasDerivAt_pow 2 ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))).comp t aSlope
    have first := ((qSlope.mul lSlope).mul sqA).mul_const (2*(env "g"))⁻¹
    have second := ((((hasDerivAt_pow 2 t).const_mul (-(env "e"))).mul sqA).mul_const (2:ℝ)⁻¹)
    have ans := ((first.add second).add (s1.const_mul ((env "b")*(env "c")⁻¹))).add (s2.const_mul ((env "b")*(env "c")*(env "e")))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log ((env "f")+(env "g")*t^2) = L
      rw [EE] at pos ⊢
      field_simp [hc,ht,den,pos.ne',hf,hg]
      ring_nf
      have hdNorm : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [hdNorm]
      ring

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp64Cx8.rubi731r164_counterexample_complex). -/
theorem rule160_listRule164Section7_3_1_counterexample_complex : ¬ rule160_listRule164Section7_3_1.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule160_listRule164Section7_3_1.conditions rule160_listRule164Section7_3_1.body rule160_listRule164Section7_3_1.result rule160_listRule164Section7_3_1.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℂ) rule160_listRule164Section7_3_1.body (by simp [rule160_listRule164Section7_3_1, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule160_listRule164Section7_3_1, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule160_listRule164Section7_3_1.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule160_listRule164Section7_3_1, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule160_listRule164Section7_3_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule160_listRule164Section7_3_1, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp64Cx9.rubi734r144_counterexample_complex). -/
theorem rule160_listRule144_counterexample_complex : ¬ rule160_listRule144.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule160_listRule144.conditions rule160_listRule144.body rule160_listRule144.result rule160_listRule144.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℂ) rule160_listRule144.body (by simp [rule160_listRule144, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule160_listRule144, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule160_listRule144.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule160_listRule144, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule160_listRule144, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule160_listRule144, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, cx_sin_one, cx_cos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, cx_sin_2, cx_cos_2, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, cx_sin_3, cx_cos_3, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, cx_sin_4, cx_cos_4, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, cx_sin_5, cx_cos_5, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, cx_sin_6, cx_cos_6, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, cx_sin_7, cx_cos_7, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, cx_sin_8, cx_cos_8, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, cx_sin_9, cx_cos_9, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, cx_sin_10, cx_cos_10, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, cx_sin_11, cx_cos_11, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_1_r164 with non-degeneracy conditions (numerically checked) -/
def rule160_listRule164Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r164_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:164"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g")) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "g")) (.int 0)]
  priority := 10003
  description := "RUBI 7.3.1 #164"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:164" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#164"

/-- integration.rubi_7_3_4_r144 with non-degeneracy conditions (numerically checked) -/
def rule160_listRule144_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r144_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:144"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g")) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "g")) (.int 0)]
  priority := 10111
  description := "RUBI 7.3.4 #144"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:144" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#144"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 1, d = 1, e = 1, f = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi731r164_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule160_listRule164Section7_3_1_counterexample_real : ¬ rule160_listRule164Section7_3_1.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule160_listRule164Section7_3_1.conditions rule160_listRule164Section7_3_1.body rule160_listRule164Section7_3_1.result rule160_listRule164Section7_3_1.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℝ) (by simp [rule160_listRule164Section7_3_1, Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule160_listRule164Section7_3_1, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule160_listRule164Section7_3_1.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule160_listRule164Section7_3_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule160_listRule164Section7_3_1, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 1, d = 1, e = 1, f = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi734r144_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule160_listRule144_counterexample_real : ¬ rule160_listRule144.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule160_listRule144.conditions rule160_listRule144.body rule160_listRule144.result rule160_listRule144.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℝ) (by simp [rule160_listRule144, Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule160_listRule144, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule160_listRule144.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule160_listRule144, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule160_listRule144, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule154_listRule142_real : rule154_listRule142.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule154_listRule142.conditions rule154_listRule142.body rule154_listRule142.result rule154_listRule142.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule154_listRule142, Defined, eval, Interp.real, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hk_m
  have hj := hc (.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [rule154_listRule142])
  simp [Cond.Holds, Defined, eval, Interp.real, im1] at hj
  obtain ⟨j, hj⟩ := hj
  have hkj : k = 2 * j := by
    have := (intValue?_eq _ _).1 hj; rw [h_m] at this
    have : (k : ℝ) = 2 * j := by linarith
    exact_mod_cast this
  have hg := hc (.gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [rule154_listRule142])
  simp [Cond.Holds, Defined, eval, Interp.real, im1, h_m] at hg
  have hk0 : k < 0 := by
    have : (k : ℝ) < 0 := by linarith
    exact_mod_cast this
  have hk1 : (k : ℝ) + 1 ≠ 0 := by
    have : (k + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have hm1' : env "m" + 1 ≠ 0 := by rw [h_m]; exact hk1
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (k + 2) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule154_listRule142.body →
      w ≠ 0 ∧ 0 < env "f" + env "g" * w ^ 2 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule154_listRule142, Defined, eval, Interp.real, i2, hk_m, hk0] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨ht0, hP, hd1, hd2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule154_listRule142, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      have hPw : env "f" + env "g" * w ^ 2 ≠ 0 := ne_of_gt hb.2.1
      have hDw' : (1 - (env "c" * w) ^ 2) ≠ 0 := (by nlinarith [hb.2.2.1, hb.2.2.2])
      simp [Defined, eval, Interp.real, i2, im1, em1, em2, hb.1, hb.2.1, hPw]
      first | done | tauto | (intro h0; apply hDw'; linear_combination h0) | (refine ⟨?_, ?_⟩ <;> first | tauto | (intro h0; apply hDw'; linear_combination h0)) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule154_listRule142, Defined, eval, recEnv, Interp.real, i2, im1, em1, hb.1, hb.2.1, hm1']
    first | done | tauto | (trace_state; sorry)
  · simp only [rule154_listRule142, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (t ^ (k + 2) * (env "a" + env "b" * Real.artanh (env "c" * t)) * (env "f" + env "g" * t ^ 2)⁻¹) t := by
      convert hΦ1 using 1; simp [eval, Interp.real, i2, im1, em2]
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (k + 1) * (env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) * (1 - (env "c" * t) ^ 2)⁻¹) t := by
      convert hΦ2 using 1; simp [eval, Interp.real, i2, im1, em1]; first | ring1 | (left; ring1) | (congr 1; ring1) | (trace_state; sorry)
    have hfun : (fun w => eval Interp.real (recEnv env (rule154_listRule142.integrals.map (·.1)) Φ "x" w) rule154_listRule142.result) =
        fun w => w ^ (k + 1) * (env "d" + env "e" * Real.log (env "f" + env "g" * w ^ 2)) * (env "a" + env "b" * Real.artanh (env "c" * w)) * (env "m" + 1)⁻¹ + -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹ * Φ "I1" w + -1 * env "b" * env "c" * (env "m" + 1)⁻¹ * Φ "I2" w := by
      funext w; simp [rule154_listRule142, eval, recEnv, Interp.real, i2, im1, em1]
      try ring1
    have hEF : eval Interp.real (Function.update env "x" t) rule154_listRule142.body = t ^ k * ((env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) * (env "a" + env "b" * Real.artanh (env "c" * t))) := by
      simp [rule154_listRule142, eval, Interp.real, i2, hk_m]
      try ring1
    rw [hfun, hEF]
    have hPd : HasDerivAt (fun w => env "f" + env "g" * w ^ 2) (env "g" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f")
    have hL := ((hPd.log (ne_of_gt hP)).const_mul (env "e")).const_add (env "d")
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hX := hasDerivAt_zpow (k + 1) t (Or.inl ht0)
    refine (((((hX.mul hL).mul hM).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have hPt : env "f" + env "g" * t ^ 2 ≠ 0 := ne_of_gt hP
    have hDt' : (1 - (env "c" * t) ^ 2) ≠ 0 := (by nlinarith [hd1, hd2])
    rw [zpow_add₀ ht0 k 2, zpow_add_one₀ ht0 k, h_m]
    generalize t ^ k = Tk
    generalize Real.artanh (env "c" * t) = AT
    generalize Real.log (env "f" + env "g" * t ^ 2) = LG
    push_cast
    field_simp
    ring

theorem rule154_listRule162Section7_3_1_real : rule154_listRule162Section7_3_1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule154_listRule162Section7_3_1.conditions rule154_listRule162Section7_3_1.body rule154_listRule162Section7_3_1.result rule154_listRule162Section7_3_1.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule154_listRule162Section7_3_1, Defined, eval, Interp.real, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hk_m
  have hj := hc (.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [rule154_listRule162Section7_3_1])
  simp [Cond.Holds, Defined, eval, Interp.real, im1] at hj
  obtain ⟨j, hj⟩ := hj
  have hkj : k = 2 * j := by
    have := (intValue?_eq _ _).1 hj; rw [h_m] at this
    have : (k : ℝ) = 2 * j := by linarith
    exact_mod_cast this
  have hg := hc (.gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [rule154_listRule162Section7_3_1])
  simp [Cond.Holds, Defined, eval, Interp.real, im1, h_m] at hg
  have hk0 : k < 0 := by
    have : (k : ℝ) < 0 := by linarith
    exact_mod_cast this
  have hk1 : (k : ℝ) + 1 ≠ 0 := by
    have : (k + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have hm1' : env "m" + 1 ≠ 0 := by rw [h_m]; exact hk1
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (k + 2) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule154_listRule162Section7_3_1.body →
      w ≠ 0 ∧ 0 < env "f" + env "g" * w ^ 2 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule154_listRule162Section7_3_1, Defined, eval, Interp.real, i2, hk_m, hk0] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨ht0, hP, hd1, hd2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule154_listRule162Section7_3_1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      have hPw : env "f" + env "g" * w ^ 2 ≠ 0 := ne_of_gt hb.2.1
      have hDw' : (1 - (env "c" * w) ^ 2) ≠ 0 := (by nlinarith [hb.2.2.1, hb.2.2.2])
      simp [Defined, eval, Interp.real, i2, im1, em1, em2, hb.1, hb.2.1, hPw]
      first | done | tauto | (intro h0; apply hDw'; linear_combination h0) | (refine ⟨?_, ?_⟩ <;> first | tauto | (intro h0; apply hDw'; linear_combination h0)) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule154_listRule162Section7_3_1, Defined, eval, recEnv, Interp.real, i2, im1, em1, hb.1, hb.2.1, hm1']
    first | done | tauto | (trace_state; sorry)
  · simp only [rule154_listRule162Section7_3_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (t ^ (k + 2) * (env "a" + env "b" * Real.artanh (env "c" * t)) * (env "f" + env "g" * t ^ 2)⁻¹) t := by
      convert hΦ1 using 1; simp [eval, Interp.real, i2, im1, em2]
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (k + 1) * (env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) * (1 - (env "c" * t) ^ 2)⁻¹) t := by
      convert hΦ2 using 1; simp [eval, Interp.real, i2, im1, em1]; first | ring1 | (left; ring1) | (congr 1; ring1) | (trace_state; sorry)
    have hfun : (fun w => eval Interp.real (recEnv env (rule154_listRule162Section7_3_1.integrals.map (·.1)) Φ "x" w) rule154_listRule162Section7_3_1.result) =
        fun w => w ^ (k + 1) * (env "d" + env "e" * Real.log (env "f" + env "g" * w ^ 2)) * (env "a" + env "b" * Real.artanh (env "c" * w)) * (env "m" + 1)⁻¹ + -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹ * Φ "I1" w + -1 * env "b" * env "c" * (env "m" + 1)⁻¹ * Φ "I2" w := by
      funext w; simp [rule154_listRule162Section7_3_1, eval, recEnv, Interp.real, i2, im1, em1]
      try ring1
    have hEF : eval Interp.real (Function.update env "x" t) rule154_listRule162Section7_3_1.body = t ^ k * ((env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) * (env "a" + env "b" * Real.artanh (env "c" * t))) := by
      simp [rule154_listRule162Section7_3_1, eval, Interp.real, i2, hk_m]
      try ring1
    rw [hfun, hEF]
    have hPd : HasDerivAt (fun w => env "f" + env "g" * w ^ 2) (env "g" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f")
    have hL := ((hPd.log (ne_of_gt hP)).const_mul (env "e")).const_add (env "d")
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hX := hasDerivAt_zpow (k + 1) t (Or.inl ht0)
    refine (((((hX.mul hL).mul hM).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have hPt : env "f" + env "g" * t ^ 2 ≠ 0 := ne_of_gt hP
    have hDt' : (1 - (env "c" * t) ^ 2) ≠ 0 := (by nlinarith [hd1, hd2])
    rw [zpow_add₀ ht0 k 2, zpow_add_one₀ ht0 k, h_m]
    generalize t ^ k = Tk
    generalize Real.artanh (env "c" * t) = AT
    generalize Real.log (env "f" + env "g" * t ^ 2) = LG
    push_cast
    field_simp
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule153_listRule161Section7_3_1_real : rule153_listRule161Section7_3_1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule153_listRule161Section7_3_1.conditions rule153_listRule161Section7_3_1.body rule153_listRule161Section7_3_1.result rule153_listRule161Section7_3_1.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule153_listRule161Section7_3_1, Defined, eval, Interp.real, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule153_listRule161Section7_3_1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule153_listRule161Section7_3_1, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule153_listRule161Section7_3_1, Defined, eval, recEnv, Interp.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule153_listRule161Section7_3_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule153_listRule161Section7_3_1, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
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

theorem rule153_listRule141_real : rule153_listRule141.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule153_listRule141.conditions rule153_listRule141.body rule153_listRule141.result rule153_listRule141.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule153_listRule141, Defined, eval, Interp.real, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule153_listRule141, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule153_listRule141, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule153_listRule141, Defined, eval, recEnv, Interp.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule153_listRule141, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule153_listRule141, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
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

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule160_listRule164Section7_3_1_nondegenerate_real : rule160_listRule164Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule160_listRule164Section7_3_1_nondegenerate.conditions rule160_listRule164Section7_3_1_nondegenerate.body
    rule160_listRule164Section7_3_1_nondegenerate.result rule160_listRule164Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "c" ^ 2 * env "f" + env "g" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "g"))
      (.int 0)) (by simp [rule160_listRule164Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hg : env "g" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "g")) (.int 0)) (by simp [rule160_listRule164Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg' : env "g" = -(env "c" ^ 2 * env "f") := by linear_combination hrel
  have hcz : env "c" ≠ 0 := by
    intro h; apply hg; rw [hg', h]; ring
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule160_listRule164Section7_3_1_nondegenerate.body →
      0 < env "f" + env "g" * w ^ 2 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule160_listRule164Section7_3_1_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨hL0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule160_listRule164Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      simp [Defined, eval, Interp.real, Toolkit.intValue_real_two, hB.1, hB.2.1, hB.2.2]
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      have hq := S7_3.one_sub_sq_mul_ne hB.2.1 hB.2.2
      simp [Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hB.2.1, hB.2.2, sub_eq_add_neg] at hq ⊢
      exact hq
  · filter_upwards [hF] with w hw
    have hB := hD w hw
    simp [rule160_listRule164Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hg, hcz, hB.1,
      hB.2.1, hB.2.2]
  · simp only [rule160_listRule164Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) *
        (env "a" + env "b" * Real.artanh (env "c" * t))) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ 2 * (env "a" + env "b" * Real.artanh (env "c" * t)) *
        (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real
        (recEnv env (rule160_listRule164Section7_3_1_nondegenerate.integrals.map (·.1)) Φ "x" w) rule160_listRule164Section7_3_1_nondegenerate.result) =
        fun w => (env "f" + env "g" * w ^ 2) *
              (env "d" + env "e" * Real.log (env "f" + env "g" * w ^ 2)) *
              (env "a" + env "b" * Real.artanh (env "c" * w)) ^ 2 * (2 * env "g")⁻¹ +
            -(env "e" * 2⁻¹) * (w ^ 2 * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ 2) +
            env "b" * (env "c")⁻¹ * Φ "I1" w + env "b" * env "c" * env "e" * Φ "I2" w := by
      funext w
      simp [rule160_listRule164Section7_3_1_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      try ring
    have hEF : eval Interp.real (Function.update env "x" t) rule160_listRule164Section7_3_1_nondegenerate.body =
        t * (env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) ^ 2 := by
      simp [rule160_listRule164Section7_3_1_nondegenerate, eval, Interp.real, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_mul h1 h2).const_mul (env "b")).const_add (env "a")
    have hQ := Toolkit.hasDerivAt_real_even_quadratic_alt (env "f") (env "g") t
    have hLn := (hQ.log hL0.ne').const_mul (env "e") |>.const_add (env "d")
    have hA2 := hA.pow 2
    have hX2 := hasDerivAt_pow 2 t
    refine (((((hQ.mul hLn).mul hA2).mul_const _).add
      ((hX2.mul hA2).const_mul _)).add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply]
    have hD' := S7_3.one_sub_sq_mul_ne h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    have hL' : env "f" + env "g" * t ^ 2 ≠ 0 := hL0.ne'
    have hf : env "f" ≠ 0 := by
      intro h; apply hg; rw [hg', h]; ring
    have hfac : env "f" + env "g" * t ^ 2 = env "f" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [hg']; ring
    generalize Real.log (env "f" + env "g" * t ^ 2) = L
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = A
    rw [hfac] at hL' ⊢
    rw [hg']
    field_simp
    ring

theorem rule160_listRule144_nondegenerate_real : rule160_listRule144_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule160_listRule144_nondegenerate.conditions rule160_listRule144_nondegenerate.body
    rule160_listRule144_nondegenerate.result rule160_listRule144_nondegenerate.integrals
  exact rule160_listRule164Section7_3_1_nondegenerate_real

end

end OSR.Rubi.S7_3_4
