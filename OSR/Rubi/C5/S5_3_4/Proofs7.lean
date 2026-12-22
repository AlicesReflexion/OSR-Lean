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
public import OSR.Rubi.C5.S5_3.Lemmas
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec159
public import OSR.Toolkit.LocalSimp.Lp47HyperLog
public import OSR.Toolkit.LocalSimp.Lp48HyperLog
public import OSR.Toolkit.Lp60Cx13
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_4

section
attribute [local simp] _root_.OSR.Toolkit.lp47HyperLog_iN _root_.OSR.Toolkit.lp47HyperLog_i2
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem cotWeightedLogParts_parameters (env : String → ℝ) (gs : ∀ g∈rule155.conditions,g.Holds .real env) :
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
  obtain ⟨j,hj,ej⟩ := cotWeightedLogParts_parameters env gs
  let m := 2*j
  have em : env "m"=(m:ℝ) := by simpa [m] using ej
  have hm := (intValue?_eq _ m).2 em
  have h1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have h2 : intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  have denM : env "m"+1 ≠ 0 := by
    have e : (j:ℝ)≤ -1 := by exact_mod_cast (show j≤ -1 by omega)
    linarith
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule155.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [rule155,Defined,eval,Interp.real,hm,h1,h2,denM] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := S5_3.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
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
    have ans := ((((dw.mul lSlope).mul aSlope).mul_const (env "m"+1)⁻¹).add (s1.const_mul (2*env "e"*env "g"*(env "m"+1)⁻¹)).neg).add (s2.const_mul (env "b"*env "c"*(env "m"+1)⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq]
      simp only [pow_one,div_eq_mul_inv]
      rw [show m+2=(m+1)+1 by ring,zpow_add_one₀ ht (m+1),zpow_add_one₀ ht m]
      generalize t^m = P
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log (env "f"+env "g"*t^2) = B
      field_simp [l0,den,denM]; ring

end

section
attribute [local simp] _root_.OSR.Toolkit.lp48HyperLog_iN _root_.OSR.Toolkit.lp48HyperLog_i2
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem downpow (x:ℝ) (q:ℤ) (hq:0<q) : x^q=x^(q-1)*x := by
  by_cases z:x=0
  · simp [z,zero_zpow _ hq.ne']
  · rw [← zpow_add_one₀ z];congr 1;ring

theorem rule161_real : rule161.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule161.conditions rule161.body rule161.result rule161.integrals
  intro env gs t source
  have gE := gs _ (show rule161.conditions[0]! ∈ rule161.conditions by simp [rule161])
  norm_num [rule161,Defined,eval,Interp.real,Cond.Holds] at gE
  have EE : env "g"=((env "c")^2*env "f") := by linarith
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule161.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + ((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.arctan (y⁻¹*(env "c")⁻¹)) (-env "c"/(1 + ((env "c")^2*z^2))) z := by
    norm_num [rule161,Defined,eval,Interp.real] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have ang := S5_3.cot_deriv line ct
    have denEq : 1+(env "c"*z)^2=1 + ((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at ang
    exact ⟨hc,hz,by positivity,ang⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have gp (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) rule161.body) : 0<env "f"+env "g"*z^2 := by
    norm_num [rule161,Defined,eval,Interp.real] at hz;tauto
  have pos := gp t source.self_of_nhds
  have hf : (env "f")≠0 := by intro y;simp [EE,y] at pos
  have hg : (env "g")≠0 := by rw [EE];exact (mul_ne_zero (pow_ne_zero _ hc) hf)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rule161,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rule161,Defined,eval,Interp.real,hf,hg,hc,hz,dz] at h ⊢; grind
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
    have sqA := (hasDerivAt_pow 2 ((env "a")+(env "b")*Real.arctan (t⁻¹*(env "c")⁻¹))).comp t aSlope
    have first := ((qSlope.mul lSlope).mul sqA).mul_const (2*(env "g"))⁻¹
    have second := ((((hasDerivAt_pow 2 t).const_mul (-(env "e"))).mul sqA).mul_const (2:ℝ)⁻¹)
    have ans := ((first.add second).add (s1.const_mul ((env "b")*(env "c")⁻¹))).add (s2.const_mul (-(env "b")*(env "c")*(env "e")))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      generalize Real.arctan (t⁻¹*(env "c")⁻¹) = A
      generalize Real.log ((env "f")+(env "g")*t^2) = L
      rw [EE] at pos ⊢
      field_simp [hc,ht,den,pos.ne',hf,hg]
      ring_nf

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with f = 2 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR4.r24_counterexample_real). -/
theorem rule160_counterexample_real : ¬ rule160.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule160.conditions rule160.body rule160.result rule160.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "f" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule160, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule160, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule160.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "f" then (2 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule160, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule160, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule160, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp60Cx13_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp60Cx13_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp60Cx13_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp60Cx13_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp60Cx13_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp60Cx13_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx13_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp60Cx13_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp60Cx13_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp60Cx13_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx13_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp60Cx13_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp60Cx13_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp60Cx13_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx13_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp60Cx13_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp60Cx13_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp60Cx13_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx13_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp60Cx13_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp60Cx13_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp60Cx13_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx13_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp60Cx13_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp60Cx13_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp60Cx13_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx13_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp60Cx13_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp60Cx13_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp60Cx13_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx13_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp60Cx13_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp60Cx13_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp60Cx13_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx13_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp60Cx13_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp60Cx13_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp60Cx13_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx13_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp60Cx13_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp60Cx13_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp60Cx13_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx13_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp60Cx13_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp60Cx13_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp60Cx13_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp60Cx13_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp60Cx13_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp60Cx13_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx13.rubi534r144_counterexample_complex). -/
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
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℂ) rule160_listRule144.body (by simp [rule160_listRule144, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, lp60Cx13_cx_sqrt_eq_zero, lp60Cx13_cx_sqrt_one, lp60Cx13_cx_sqrt_2, lp60Cx13_cx_sqrt_inv_2, lp60Cx13_cx_sqrt_3, lp60Cx13_cx_sqrt_inv_3, lp60Cx13_cx_sqrt_4, lp60Cx13_cx_sqrt_inv_4, lp60Cx13_cx_sqrt_5, lp60Cx13_cx_sqrt_inv_5, lp60Cx13_cx_sqrt_6, lp60Cx13_cx_sqrt_inv_6, lp60Cx13_cx_sqrt_7, lp60Cx13_cx_sqrt_inv_7, lp60Cx13_cx_sqrt_8, lp60Cx13_cx_sqrt_inv_8, lp60Cx13_cx_sqrt_9, lp60Cx13_cx_sqrt_inv_9, lp60Cx13_cx_sqrt_10, lp60Cx13_cx_sqrt_inv_10, lp60Cx13_cx_sqrt_11, lp60Cx13_cx_sqrt_inv_11, lp60Cx13_cx_sqrt_12, lp60Cx13_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [lp60Cx13_cx_sqrt_eq_zero, lp60Cx13_cx_sqrt_one, cx_sin_one, cx_cos_one, lp60Cx13_cx_sqrt_2, lp60Cx13_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, lp60Cx13_cx_sqrt_3, lp60Cx13_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, lp60Cx13_cx_sqrt_4, lp60Cx13_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, lp60Cx13_cx_sqrt_5, lp60Cx13_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, lp60Cx13_cx_sqrt_6, lp60Cx13_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, lp60Cx13_cx_sqrt_7, lp60Cx13_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, lp60Cx13_cx_sqrt_8, lp60Cx13_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, lp60Cx13_cx_sqrt_9, lp60Cx13_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, lp60Cx13_cx_sqrt_10, lp60Cx13_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, lp60Cx13_cx_sqrt_11, lp60Cx13_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, lp60Cx13_cx_sqrt_12, lp60Cx13_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule160_listRule144, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, lp60Cx13_cx_sqrt_eq_zero, lp60Cx13_cx_sqrt_one, lp60Cx13_cx_sqrt_2, lp60Cx13_cx_sqrt_inv_2, lp60Cx13_cx_sqrt_3, lp60Cx13_cx_sqrt_inv_3, lp60Cx13_cx_sqrt_4, lp60Cx13_cx_sqrt_inv_4, lp60Cx13_cx_sqrt_5, lp60Cx13_cx_sqrt_inv_5, lp60Cx13_cx_sqrt_6, lp60Cx13_cx_sqrt_inv_6, lp60Cx13_cx_sqrt_7, lp60Cx13_cx_sqrt_inv_7, lp60Cx13_cx_sqrt_8, lp60Cx13_cx_sqrt_inv_8, lp60Cx13_cx_sqrt_9, lp60Cx13_cx_sqrt_inv_9, lp60Cx13_cx_sqrt_10, lp60Cx13_cx_sqrt_inv_10, lp60Cx13_cx_sqrt_11, lp60Cx13_cx_sqrt_inv_11, lp60Cx13_cx_sqrt_12, lp60Cx13_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [lp60Cx13_cx_sqrt_eq_zero, lp60Cx13_cx_sqrt_one, cx_sin_one, cx_cos_one, lp60Cx13_cx_sqrt_2, lp60Cx13_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, lp60Cx13_cx_sqrt_3, lp60Cx13_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, lp60Cx13_cx_sqrt_4, lp60Cx13_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, lp60Cx13_cx_sqrt_5, lp60Cx13_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, lp60Cx13_cx_sqrt_6, lp60Cx13_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, lp60Cx13_cx_sqrt_7, lp60Cx13_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, lp60Cx13_cx_sqrt_8, lp60Cx13_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, lp60Cx13_cx_sqrt_9, lp60Cx13_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, lp60Cx13_cx_sqrt_10, lp60Cx13_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, lp60Cx13_cx_sqrt_11, lp60Cx13_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, lp60Cx13_cx_sqrt_12, lp60Cx13_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule160_listRule144.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule160_listRule144, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, lp60Cx13_cx_sqrt_eq_zero, lp60Cx13_cx_sqrt_one, lp60Cx13_cx_sqrt_2, lp60Cx13_cx_sqrt_inv_2, lp60Cx13_cx_sqrt_3, lp60Cx13_cx_sqrt_inv_3, lp60Cx13_cx_sqrt_4, lp60Cx13_cx_sqrt_inv_4, lp60Cx13_cx_sqrt_5, lp60Cx13_cx_sqrt_inv_5, lp60Cx13_cx_sqrt_6, lp60Cx13_cx_sqrt_inv_6, lp60Cx13_cx_sqrt_7, lp60Cx13_cx_sqrt_inv_7, lp60Cx13_cx_sqrt_8, lp60Cx13_cx_sqrt_inv_8, lp60Cx13_cx_sqrt_9, lp60Cx13_cx_sqrt_inv_9, lp60Cx13_cx_sqrt_10, lp60Cx13_cx_sqrt_inv_10, lp60Cx13_cx_sqrt_11, lp60Cx13_cx_sqrt_inv_11, lp60Cx13_cx_sqrt_12, lp60Cx13_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [lp60Cx13_cx_sqrt_eq_zero, lp60Cx13_cx_sqrt_one, cx_sin_one, cx_cos_one, lp60Cx13_cx_sqrt_2, lp60Cx13_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, lp60Cx13_cx_sqrt_3, lp60Cx13_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, lp60Cx13_cx_sqrt_4, lp60Cx13_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, lp60Cx13_cx_sqrt_5, lp60Cx13_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, lp60Cx13_cx_sqrt_6, lp60Cx13_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, lp60Cx13_cx_sqrt_7, lp60Cx13_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, lp60Cx13_cx_sqrt_8, lp60Cx13_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, lp60Cx13_cx_sqrt_9, lp60Cx13_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, lp60Cx13_cx_sqrt_10, lp60Cx13_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, lp60Cx13_cx_sqrt_11, lp60Cx13_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, lp60Cx13_cx_sqrt_12, lp60Cx13_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule160_listRule144, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule160_listRule144, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, lp60Cx13_cx_sqrt_eq_zero, lp60Cx13_cx_sqrt_one, lp60Cx13_cx_sqrt_2, lp60Cx13_cx_sqrt_inv_2, lp60Cx13_cx_sqrt_3, lp60Cx13_cx_sqrt_inv_3, lp60Cx13_cx_sqrt_4, lp60Cx13_cx_sqrt_inv_4, lp60Cx13_cx_sqrt_5, lp60Cx13_cx_sqrt_inv_5, lp60Cx13_cx_sqrt_6, lp60Cx13_cx_sqrt_inv_6, lp60Cx13_cx_sqrt_7, lp60Cx13_cx_sqrt_inv_7, lp60Cx13_cx_sqrt_8, lp60Cx13_cx_sqrt_inv_8, lp60Cx13_cx_sqrt_9, lp60Cx13_cx_sqrt_inv_9, lp60Cx13_cx_sqrt_10, lp60Cx13_cx_sqrt_inv_10, lp60Cx13_cx_sqrt_11, lp60Cx13_cx_sqrt_inv_11, lp60Cx13_cx_sqrt_12, lp60Cx13_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [lp60Cx13_cx_sqrt_eq_zero, lp60Cx13_cx_sqrt_one, cx_sin_one, cx_cos_one, lp60Cx13_cx_sqrt_2, lp60Cx13_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, lp60Cx13_cx_sqrt_3, lp60Cx13_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, lp60Cx13_cx_sqrt_4, lp60Cx13_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, lp60Cx13_cx_sqrt_5, lp60Cx13_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, lp60Cx13_cx_sqrt_6, lp60Cx13_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, lp60Cx13_cx_sqrt_7, lp60Cx13_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, lp60Cx13_cx_sqrt_8, lp60Cx13_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, lp60Cx13_cx_sqrt_9, lp60Cx13_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, lp60Cx13_cx_sqrt_10, lp60Cx13_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, lp60Cx13_cx_sqrt_11, lp60Cx13_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, lp60Cx13_cx_sqrt_12, lp60Cx13_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp60Cx4.r24_counterexample_complex). -/
theorem rule160_counterexample_complex : ¬ rule160.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule160.conditions rule160.body rule160.result rule160.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "f" then (2 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "f" then (2 : ℂ) else 0) (1 : ℂ) rule160.body (by simp [rule160, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S5_3.lp60Cx4_cx_sqrt_eq_zero, S5_3.lp60Cx4_cx_sqrt_one, S5_3.lp60Cx4_cx_sqrt_2, S5_3.lp60Cx4_cx_sqrt_inv_2, S5_3.lp60Cx4_cx_sqrt_3, S5_3.lp60Cx4_cx_sqrt_inv_3, S5_3.lp60Cx4_cx_sqrt_4, S5_3.lp60Cx4_cx_sqrt_inv_4, S5_3.lp60Cx4_cx_sqrt_5, S5_3.lp60Cx4_cx_sqrt_inv_5, S5_3.lp60Cx4_cx_sqrt_6, S5_3.lp60Cx4_cx_sqrt_inv_6, S5_3.lp60Cx4_cx_sqrt_7, S5_3.lp60Cx4_cx_sqrt_inv_7, S5_3.lp60Cx4_cx_sqrt_8, S5_3.lp60Cx4_cx_sqrt_inv_8, S5_3.lp60Cx4_cx_sqrt_9, S5_3.lp60Cx4_cx_sqrt_inv_9, S5_3.lp60Cx4_cx_sqrt_10, S5_3.lp60Cx4_cx_sqrt_inv_10, S5_3.lp60Cx4_cx_sqrt_11, S5_3.lp60Cx4_cx_sqrt_inv_11, S5_3.lp60Cx4_cx_sqrt_12, S5_3.lp60Cx4_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S5_3.lp60Cx4_cx_sqrt_eq_zero, S5_3.lp60Cx4_cx_sqrt_one, cx_sin_one, cx_cos_one, S5_3.lp60Cx4_cx_sqrt_2, S5_3.lp60Cx4_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S5_3.lp60Cx4_cx_sqrt_3, S5_3.lp60Cx4_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S5_3.lp60Cx4_cx_sqrt_4, S5_3.lp60Cx4_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S5_3.lp60Cx4_cx_sqrt_5, S5_3.lp60Cx4_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S5_3.lp60Cx4_cx_sqrt_6, S5_3.lp60Cx4_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S5_3.lp60Cx4_cx_sqrt_7, S5_3.lp60Cx4_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S5_3.lp60Cx4_cx_sqrt_8, S5_3.lp60Cx4_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S5_3.lp60Cx4_cx_sqrt_9, S5_3.lp60Cx4_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S5_3.lp60Cx4_cx_sqrt_10, S5_3.lp60Cx4_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S5_3.lp60Cx4_cx_sqrt_11, S5_3.lp60Cx4_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S5_3.lp60Cx4_cx_sqrt_12, S5_3.lp60Cx4_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule160, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S5_3.lp60Cx4_cx_sqrt_eq_zero, S5_3.lp60Cx4_cx_sqrt_one, S5_3.lp60Cx4_cx_sqrt_2, S5_3.lp60Cx4_cx_sqrt_inv_2, S5_3.lp60Cx4_cx_sqrt_3, S5_3.lp60Cx4_cx_sqrt_inv_3, S5_3.lp60Cx4_cx_sqrt_4, S5_3.lp60Cx4_cx_sqrt_inv_4, S5_3.lp60Cx4_cx_sqrt_5, S5_3.lp60Cx4_cx_sqrt_inv_5, S5_3.lp60Cx4_cx_sqrt_6, S5_3.lp60Cx4_cx_sqrt_inv_6, S5_3.lp60Cx4_cx_sqrt_7, S5_3.lp60Cx4_cx_sqrt_inv_7, S5_3.lp60Cx4_cx_sqrt_8, S5_3.lp60Cx4_cx_sqrt_inv_8, S5_3.lp60Cx4_cx_sqrt_9, S5_3.lp60Cx4_cx_sqrt_inv_9, S5_3.lp60Cx4_cx_sqrt_10, S5_3.lp60Cx4_cx_sqrt_inv_10, S5_3.lp60Cx4_cx_sqrt_11, S5_3.lp60Cx4_cx_sqrt_inv_11, S5_3.lp60Cx4_cx_sqrt_12, S5_3.lp60Cx4_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S5_3.lp60Cx4_cx_sqrt_eq_zero, S5_3.lp60Cx4_cx_sqrt_one, cx_sin_one, cx_cos_one, S5_3.lp60Cx4_cx_sqrt_2, S5_3.lp60Cx4_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S5_3.lp60Cx4_cx_sqrt_3, S5_3.lp60Cx4_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S5_3.lp60Cx4_cx_sqrt_4, S5_3.lp60Cx4_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S5_3.lp60Cx4_cx_sqrt_5, S5_3.lp60Cx4_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S5_3.lp60Cx4_cx_sqrt_6, S5_3.lp60Cx4_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S5_3.lp60Cx4_cx_sqrt_7, S5_3.lp60Cx4_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S5_3.lp60Cx4_cx_sqrt_8, S5_3.lp60Cx4_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S5_3.lp60Cx4_cx_sqrt_9, S5_3.lp60Cx4_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S5_3.lp60Cx4_cx_sqrt_10, S5_3.lp60Cx4_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S5_3.lp60Cx4_cx_sqrt_11, S5_3.lp60Cx4_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S5_3.lp60Cx4_cx_sqrt_12, S5_3.lp60Cx4_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule160.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "f" then (2 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule160, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S5_3.lp60Cx4_cx_sqrt_eq_zero, S5_3.lp60Cx4_cx_sqrt_one, S5_3.lp60Cx4_cx_sqrt_2, S5_3.lp60Cx4_cx_sqrt_inv_2, S5_3.lp60Cx4_cx_sqrt_3, S5_3.lp60Cx4_cx_sqrt_inv_3, S5_3.lp60Cx4_cx_sqrt_4, S5_3.lp60Cx4_cx_sqrt_inv_4, S5_3.lp60Cx4_cx_sqrt_5, S5_3.lp60Cx4_cx_sqrt_inv_5, S5_3.lp60Cx4_cx_sqrt_6, S5_3.lp60Cx4_cx_sqrt_inv_6, S5_3.lp60Cx4_cx_sqrt_7, S5_3.lp60Cx4_cx_sqrt_inv_7, S5_3.lp60Cx4_cx_sqrt_8, S5_3.lp60Cx4_cx_sqrt_inv_8, S5_3.lp60Cx4_cx_sqrt_9, S5_3.lp60Cx4_cx_sqrt_inv_9, S5_3.lp60Cx4_cx_sqrt_10, S5_3.lp60Cx4_cx_sqrt_inv_10, S5_3.lp60Cx4_cx_sqrt_11, S5_3.lp60Cx4_cx_sqrt_inv_11, S5_3.lp60Cx4_cx_sqrt_12, S5_3.lp60Cx4_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S5_3.lp60Cx4_cx_sqrt_eq_zero, S5_3.lp60Cx4_cx_sqrt_one, cx_sin_one, cx_cos_one, S5_3.lp60Cx4_cx_sqrt_2, S5_3.lp60Cx4_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S5_3.lp60Cx4_cx_sqrt_3, S5_3.lp60Cx4_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S5_3.lp60Cx4_cx_sqrt_4, S5_3.lp60Cx4_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S5_3.lp60Cx4_cx_sqrt_5, S5_3.lp60Cx4_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S5_3.lp60Cx4_cx_sqrt_6, S5_3.lp60Cx4_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S5_3.lp60Cx4_cx_sqrt_7, S5_3.lp60Cx4_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S5_3.lp60Cx4_cx_sqrt_8, S5_3.lp60Cx4_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S5_3.lp60Cx4_cx_sqrt_9, S5_3.lp60Cx4_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S5_3.lp60Cx4_cx_sqrt_10, S5_3.lp60Cx4_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S5_3.lp60Cx4_cx_sqrt_11, S5_3.lp60Cx4_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S5_3.lp60Cx4_cx_sqrt_12, S5_3.lp60Cx4_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule160, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule160, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S5_3.lp60Cx4_cx_sqrt_eq_zero, S5_3.lp60Cx4_cx_sqrt_one, S5_3.lp60Cx4_cx_sqrt_2, S5_3.lp60Cx4_cx_sqrt_inv_2, S5_3.lp60Cx4_cx_sqrt_3, S5_3.lp60Cx4_cx_sqrt_inv_3, S5_3.lp60Cx4_cx_sqrt_4, S5_3.lp60Cx4_cx_sqrt_inv_4, S5_3.lp60Cx4_cx_sqrt_5, S5_3.lp60Cx4_cx_sqrt_inv_5, S5_3.lp60Cx4_cx_sqrt_6, S5_3.lp60Cx4_cx_sqrt_inv_6, S5_3.lp60Cx4_cx_sqrt_7, S5_3.lp60Cx4_cx_sqrt_inv_7, S5_3.lp60Cx4_cx_sqrt_8, S5_3.lp60Cx4_cx_sqrt_inv_8, S5_3.lp60Cx4_cx_sqrt_9, S5_3.lp60Cx4_cx_sqrt_inv_9, S5_3.lp60Cx4_cx_sqrt_10, S5_3.lp60Cx4_cx_sqrt_inv_10, S5_3.lp60Cx4_cx_sqrt_11, S5_3.lp60Cx4_cx_sqrt_inv_11, S5_3.lp60Cx4_cx_sqrt_12, S5_3.lp60Cx4_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S5_3.lp60Cx4_cx_sqrt_eq_zero, S5_3.lp60Cx4_cx_sqrt_one, cx_sin_one, cx_cos_one, S5_3.lp60Cx4_cx_sqrt_2, S5_3.lp60Cx4_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S5_3.lp60Cx4_cx_sqrt_3, S5_3.lp60Cx4_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S5_3.lp60Cx4_cx_sqrt_4, S5_3.lp60Cx4_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S5_3.lp60Cx4_cx_sqrt_5, S5_3.lp60Cx4_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S5_3.lp60Cx4_cx_sqrt_6, S5_3.lp60Cx4_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S5_3.lp60Cx4_cx_sqrt_7, S5_3.lp60Cx4_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S5_3.lp60Cx4_cx_sqrt_8, S5_3.lp60Cx4_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S5_3.lp60Cx4_cx_sqrt_9, S5_3.lp60Cx4_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S5_3.lp60Cx4_cx_sqrt_10, S5_3.lp60Cx4_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S5_3.lp60Cx4_cx_sqrt_11, S5_3.lp60Cx4_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S5_3.lp60Cx4_cx_sqrt_12, S5_3.lp60Cx4_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_4_r144 with non-degeneracy conditions (numerically checked) -/
def rule160_nondegenerate : CRule where
  id := "integration.rubi_5_3_4_r144_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:144"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")),
    .ne (.app2 .mul (.int 2) (.var "g")) (.int 0)]
  priority := 11898
  description := "RUBI 5.3.4 #144"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:144" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#144"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule154_real : rule154.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule154.conditions rule154.body rule154.result rule154.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule154, Defined, eval, Interp.real, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hk_m
  have hj := hc (.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [rule154])
  simp [Cond.Holds, Defined, eval, Interp.real, im1] at hj
  obtain ⟨j, hj⟩ := hj
  have hkj : k = 2 * j := by
    have := (intValue?_eq _ _).1 hj; rw [h_m] at this
    have : (k : ℝ) = 2 * j := by linarith
    exact_mod_cast this
  have hg := hc (.gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [rule154])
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
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule154.body →
      w ≠ 0 ∧ 0 < env "f" + env "g" * w ^ 2 ∧ True := by
    intro w h
    simp [rule154, Defined, eval, Interp.real, i2, hk_m, hk0] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨ht0, hP, -⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule154, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      have hPw : env "f" + env "g" * w ^ 2 ≠ 0 := ne_of_gt hb.2.1
      have hDw' : (1 + (env "c" * w) ^ 2) ≠ 0 := (by positivity)
      simp [Defined, eval, Interp.real, i2, im1, em1, em2, hb.1, hb.2.1, hPw]
      first | done | tauto | (intro h0; apply hDw'; linear_combination h0) | (refine ⟨?_, ?_⟩ <;> first | tauto | (intro h0; apply hDw'; linear_combination h0)) | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule154, Defined, eval, recEnv, Interp.real, i2, im1, em1, hb.1, hb.2.1, hm1']
    first | done | tauto | (trace_state; sorry)
  · simp only [rule154, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (t ^ (k + 2) * (env "a" + env "b" * Real.arctan (env "c" * t)) * (env "f" + env "g" * t ^ 2)⁻¹) t := by
      convert hΦ1 using 1; simp [eval, Interp.real, i2, im1, em2]
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (k + 1) * (env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) * (1 + (env "c" * t) ^ 2)⁻¹) t := by
      convert hΦ2 using 1; simp [eval, Interp.real, i2, im1, em1]; first | ring1 | (left; ring1) | (congr 1; ring1) | (trace_state; sorry)
    have hfun : (fun w => eval Interp.real (recEnv env (rule154.integrals.map (·.1)) Φ "x" w) rule154.result) =
        fun w => w ^ (k + 1) * (env "d" + env "e" * Real.log (env "f" + env "g" * w ^ 2)) * (env "a" + env "b" * Real.arctan (env "c" * w)) * (env "m" + 1)⁻¹ + -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹ * Φ "I1" w + -1 * env "b" * env "c" * (env "m" + 1)⁻¹ * Φ "I2" w := by
      funext w; simp [rule154, eval, recEnv, Interp.real, i2, im1, em1]
      try ring1
    have hEF : eval Interp.real (Function.update env "x" t) rule154.body = t ^ k * ((env "d" + env "e" * Real.log (env "f" + env "g" * t ^ 2)) * (env "a" + env "b" * Real.arctan (env "c" * t))) := by
      simp [rule154, eval, Interp.real, i2, hk_m]
      try ring1
    rw [hfun, hEF]
    have hPd : HasDerivAt (fun w => env "f" + env "g" * w ^ 2) (env "g" * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (env "g")).const_add (env "f")
    have hL := ((hPd.log (ne_of_gt hP)).const_mul (env "e")).const_add (env "d")
    have hcx : HasDerivAt (fun w => env "c" * w) (env "c") t := by
      simpa using (hasDerivAt_id t).const_mul (env "c")
    have hM := (((Real.hasDerivAt_arctan' _).comp t hcx).const_mul (env "b")).const_add (env "a")
    have hX := hasDerivAt_zpow (k + 1) t (Or.inl ht0)
    refine (((((hX.mul hL).mul hM).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have hPt : env "f" + env "g" * t ^ 2 ≠ 0 := ne_of_gt hP
    have hDt' : (1 + (env "c" * t) ^ 2) ≠ 0 := (by positivity)
    rw [zpow_add₀ ht0 k 2, zpow_add_one₀ ht0 k, h_m]
    generalize t ^ k = Tk
    generalize Real.arctan (env "c" * t) = AT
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

/-- counterexample: at b = 1, d = 1, e = 1, f = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi534r144_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule160_listRule144_counterexample_real : ¬ rule160_listRule144.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule160_listRule144.conditions rule160_listRule144.body rule160_listRule144.result rule160_listRule144.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) (1 : ℝ) (by simp [rule160_listRule144, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg] <;> first | (norm_num [Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec159_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec159_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule160_listRule144, Defined, eval, Interp.real, Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg] <;> first | (norm_num [Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg]; done) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 3) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 1); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 2); linarith) | (intro h; have := Real.sinh_pos_iff.2 (by norm_num : (0:ℝ) < 3); linarith) | (intro h; have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (x := 1); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 2) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | (intro h; have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := 3) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]); linarith) | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec159_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec159_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec159_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule160_listRule144.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "f" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule160_listRule144, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule160_listRule144, Defined, eval, Interp.real, Toolkit.integrationRec159_iv0, Toolkit.integrationRec159_iv1, Toolkit.integrationRec159_iv2, Toolkit.integrationRec159_iv3, Toolkit.integrationRec159_iv4, Toolkit.integrationRec159_ivm1, Toolkit.integrationRec159_ivm2, Toolkit.integrationRec159_ivm3, Toolkit.integrationRec159_ivm4, Toolkit.integrationRec159_ivm5, Toolkit.integrationRec159_ivm6, Toolkit.integrationRec159_ivm7, Toolkit.integrationRec159_ivm8, Toolkit.integrationRec159_ivm9, Toolkit.integrationRec159_ivm10, Toolkit.integrationRec159_ivm11, Toolkit.integrationRec159_ivm12, Toolkit.integrationRec159_ivnat, Toolkit.integrationRec159_ivneg, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule153_real : rule153.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule153.conditions rule153.body rule153.result rule153.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule153, Defined, eval, Interp.real, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule153, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule153, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule153, Defined, eval, recEnv, Interp.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule153, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rule153, eval, recEnv, Interp.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (env "d")).add (hΦ2.const_mul (env "e")))
    convert hD using 1
    · funext v
      simp [rule153, eval, recEnv, Interp.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rule153, eval, Interp.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rule153_complex : rule153.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule153.conditions rule153.body rule153.result rule153.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule153, Defined, eval, Interp.complex, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule153, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule153, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule153, Defined, eval, recEnv, Interp.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule153, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rule153, eval, recEnv, Interp.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (env "d")).add (hΦ2.const_mul (env "e")))
    convert hD using 1
    · funext v
      simp [rule153, eval, recEnv, Interp.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rule153, eval, Interp.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rule160_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule160_nondegenerate_real : rule160_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule160_nondegenerate.conditions rule160_nondegenerate.body rule160_nondegenerate.result rule160_nondegenerate.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have hn4 : Interp.real.toInt? (4 : ℝ) = some 4 := by simpa using Interp.toInt?_cast Interp.real 4
  have hn5 : Interp.real.toInt? (5 : ℝ) = some 5 := by simpa using Interp.toInt?_cast Interp.real 5
  have hn6 : Interp.real.toInt? (6 : ℝ) = some 6 := by simpa using Interp.toInt?_cast Interp.real 6
  have hn7 : Interp.real.toInt? (7 : ℝ) = some 7 := by simpa using Interp.toInt?_cast Interp.real 7
  have hn8 : Interp.real.toInt? (8 : ℝ) = some 8 := by simpa using Interp.toInt?_cast Interp.real 8
  have hmm3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := by simpa using Interp.toInt?_cast Interp.real (-3)
  have hmm4 : Interp.real.toInt? (-4 : ℝ) = some (-4) := by simpa using Interp.toInt?_cast Interp.real (-4)
  have hmm5 : Interp.real.toInt? (-5 : ℝ) = some (-5) := by simpa using Interp.toInt?_cast Interp.real (-5)
  have hmm6 : Interp.real.toInt? (-6 : ℝ) = some (-6) := by simpa using Interp.toInt?_cast Interp.real (-6)
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, Interp.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, Interp.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, Interp.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, Interp.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, Interp.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, Interp.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, Interp.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, Interp.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, Interp.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, Interp.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, Interp.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, Interp.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, Interp.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, Interp.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, Interp.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, Interp.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, Interp.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, Interp.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, Interp.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, Interp.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, Interp.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, Interp.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine antiderivRec_open2 Calc.real _ (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) ((rule160_nondegenerate.integrals[0]!).2) ((rule160_nondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [dln, darctan, rule160_nondegenerate, Defined, eval, h2] at h0
  have hc0 := hcs (.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f"))) (by simp [rule160_nondegenerate])
  simp [Cond.Holds, Defined, eval, h2] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.int 2) (.var "g")) (.int 0)) (by simp [rule160_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc1
  have hnzc : env "c" ≠ 0 := by
    intro h0c
    have h0g : env "g" = 0 := by simpa [h0c] using hc0
    simp [h0g] at hc1
  have hnzf : env "f" ≠ 0 := by
    intro h0f
    have h0g : env "g" = 0 := by simpa [h0f] using hc0
    simp [h0g] at hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hnzc]
  · simp [Defined]
  · simp [Calc.real, eval, Ok, Expr.varList, hm1, h2, hc0, hnzc, hnzf]
    simp_all
  · simp [dln, darctan, Defined, eval, hm1, h2, hc0, hnzc, hnzf]
    simp_all
  · simp [Calc.real, rule160_nondegenerate, eval, Ok, Expr.varList, h2, hc0]
    simp_all
  · simp [dln, darctan, rule160_nondegenerate, Defined, eval, h2, hc0]
    simp_all
  · simp [Calc.real, rule160_nondegenerate, eval, Ok, Expr.varList, hm1, h2, hnzc]
    positivity
  · simp [darctan, rule160_nondegenerate, Defined, eval, hm1, h2, hnzc]
    positivity
  · simp [rule160_nondegenerate, eval, d, hm1, h2, hm11, hn21, hc0]
    field_simp
    ring1

end

end OSR.Rubi.S5_3_4
