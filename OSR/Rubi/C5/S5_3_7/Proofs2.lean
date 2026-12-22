module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_3.Lemmas
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.HyperbolicSine
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.InverseTangent
public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_7

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rule46_real : rule46.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule46.conditions rule46.body rule46.result rule46.integrals
  intro env guards t source
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [rule46,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
  · filter_upwards [source] with w hw
    norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
    all_goals grind
  · simp only [rule46,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at ht
    have hang := ((OSR.Lp41HyperAngles.cotTanh (env "a"+env "b"*t) (by tauto))).comp t hphase
    have hex := (hasDerivAt_id t).mul hang
    have hres := hΦ.const_mul (env "b")
    apply (hex.add hres).congr_deriv
    simp only [Function.comp_apply,id_eq,one_mul,dbl]
    ring

theorem rule48_real : rule48.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule48.conditions rule48.body rule48.result rule48.integrals
  intro env guards t source
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [rule48,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [rule48,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
  · filter_upwards [source] with w hw
    norm_num [rule48,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at hw ⊢
    all_goals grind
  · simp only [rule48,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [rule48,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [rule48,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real] at ht
    have hang := ((OSR.Lp41HyperAngles.cotCoth (env "a"+env "b"*t))).comp t hphase
    have hex := (hasDerivAt_id t).mul hang
    have hres := hΦ.const_mul (env "b")
    apply (hex.add hres.neg).congr_deriv
    simp only [Function.comp_apply,id_eq,one_mul,dbl]
    ring

/-- `S5_3_7.rule50_nondegenerate`, stated through its shared definition. -/
def rule50_nondegenerate : CRule := Toolkit.weightedCotTanhNondeg

theorem rule50_nondegenerate_real : rule50_nondegenerate.Holds .real := by
  show Toolkit.weightedCotTanhNondeg.Holds .real
  change AntiderivRecHolds Interp.real "x" Toolkit.weightedCotTanhNondeg.conditions Toolkit.weightedCotTanhNondeg.body Toolkit.weightedCotTanhNondeg.result Toolkit.weightedCotTanhNondeg.integrals
  intro env guards t source
  have one := guards (.int (.var "m")) (by simp [Toolkit.weightedCotTanhNondeg, rule50, Toolkit.lp41HyperRules_corrected])
  obtain ⟨_,m,hm⟩ := one
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq _ _).mp hm
  have isu : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have gp := guards (.gt (.var "m") (.int 0)) (by simp [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected])
  have gf := guards Toolkit.slopeGuard (by simp [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected])
  norm_num [Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real] at gp gf
  have hmpos : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hp : (0:ℤ) ≤ m+1 := by omega
  have mp : env "m"+1 ≠ 0 := by linarith
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    grind
  · filter_upwards [source] with w hw
    norm_num [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    all_goals grind
  · simp only [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [Toolkit.weightedCotTanhNondeg,rule50,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at ht
    have hang := ((OSR.Lp41HyperAngles.cotTanh (env "a"+env "b"*t) (by tauto))).comp t hphase
    have lin : HasDerivAt (fun w:ℝ => env "e"+env "f"*w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hp)).comp t lin
    have hex := (hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)
    have hres := hΦ.const_mul (env "b"*((env "m"+1)⁻¹*(env "f")⁻¹))
    apply (hex.add hres).congr_deriv
    simp only [Function.comp_apply,add_sub_cancel_right,Int.cast_add,Int.cast_one,dbl]
    rw [← em]
    field_simp [gf,mp]
    all_goals ring

end

section
attribute [local simp] _root_.OSR.Toolkit.tanh_one _root_.OSR.Toolkit.real_sinh_one_ne_zero _root_.OSR.Toolkit.sin_at _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.coth_one _root_.OSR.Toolkit.cot_at _root_.OSR.Toolkit.cos_at
open OSR OSR.Calculus Filter Topology

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule50_counterexample_real : ¬ rule50.Holds .real := by
  apply Toolkit.badRec rule50 rfl (Toolkit.lp41HyperSamples_sample 1 0) 0
  · intro i hi
    simp only [rule50, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · norm_num [rule50, Cond.Holds, Defined, eval, Interp.real, Toolkit.lp41HyperSamples_sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [rule50, Defined, eval, Interp.real, Toolkit.lp41HyperSamples_sample]
  · intro Φ
    norm_num [rule50, Defined, eval, recEnv, Interp.real, Toolkit.lp41HyperSamples_sample]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with m = 1 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but the result is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR4.r43_counterexample_real). -/
theorem rule49_counterexample_real : ¬ rule49.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule49.conditions rule49.body rule49.result rule49.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "m" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule49, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule49, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num))
    (fun h w => w * (((rule49.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule49, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule49, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule49, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx12.rubi537r47_counterexample_complex). -/
theorem rule49_listRule47_counterexample_complex : ¬ rule49_listRule47.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule49_listRule47.conditions rule49_listRule47.body rule49_listRule47.result rule49_listRule47.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "e" ∨ s = "m" then 1 else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "e" ∨ s = "m" then 1 else 0) (1 : ℂ) rule49_listRule47.body (by simp [rule49_listRule47, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule49_listRule47, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule49_listRule47.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "e" ∨ s = "m" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule49_listRule47, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule49_listRule47, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule49_listRule47, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx4.r43_counterexample_complex). -/
theorem rule49_counterexample_complex : ¬ rule49.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule49.conditions rule49.body rule49.result rule49.integrals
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
  refine not_antiderivRecHolds_result (fun s => if s = "m" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "m" then (1 : ℂ) else 0) (1 : ℂ) rule49.body (by simp [rule49, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule49, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((rule49.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "m" then (1 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [rule49, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [rule49, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule49, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_7_r47 with non-degeneracy conditions (numerically checked) -/
def rule49_nondegenerate : CRule where
  id := "integration.rubi_5_3_7_r47_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9715
  description := "RUBI 5.3.7 #47"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:47" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#47"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

theorem rule49_nondegenerate_real : rule49_nondegenerate.Holds .real := by
  apply openDerivative rule49_nondegenerate.body (explicitPart rule49_nondegenerate.result)
    (rule49_nondegenerate.integrals[0]!).2 (coefficient rule49_nondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  have hg := hc _ (show rule49_nondegenerate.conditions[0]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate])
  obtain ⟨_, m, hm⟩ := hg
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq _ _).mp hm
  have isu : intValue? (env "m"+1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have gp := hc _ (show rule49_nondegenerate.conditions[1]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate])
  have gd := hc _ (show rule49_nondegenerate.conditions[2]! ∈ rule49_nondegenerate.conditions by simp [rule49_nondegenerate])
  norm_num [rule49_nondegenerate, Cond.Holds, eval, Defined, Interp.real] at gp gd
  have hmp : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hmpos : 0 ≤ m+1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rule49_nondegenerate, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu]; tauto
  · filter_upwards [hF] with v hv
    norm_num [rule49_nondegenerate, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu] at hv ⊢
    grind
  · have hphase := ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
    have hlin := ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hang := (Toolkit.hasDerivAt_arctan_tanh (env "a"+env "b"*t)).comp t hphase
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hmpos)).comp t hlin
    norm_num [rule49_nondegenerate, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu]
    apply ((hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)).congr_deriv
    simp only [Function.comp_apply, id_eq, add_sub_cancel_right, Int.cast_add, Int.cast_one, mul_one]
    rw [← em]
    rw [show 2*(env "a"+env "b"*t) = 2*env "a"+2*env "b"*t by ring]
    field_simp [gd.1, gd.2]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at e = 1, m = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi537r47_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule49_listRule47_counterexample_real : ¬ rule49_listRule47.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule49_listRule47.conditions rule49_listRule47.body rule49_listRule47.result rule49_listRule47.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "e" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [rule49_listRule47, Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule49_listRule47, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule49_listRule47.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "e" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule49_listRule47, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule49_listRule47, Defined, eval, Interp.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_neg_four, Toolkit.intValue_neg_five, Toolkit.intValue_neg_six, Toolkit.intValue_neg_seven, Toolkit.intValue_neg_eight, Toolkit.intValue_neg_nine, Toolkit.intValue_neg_ten, Toolkit.intValue_neg_eleven, Toolkit.intValue_neg_twelve, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule45_real : rule45.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule45.conditions rule45.body rule45.result rule45.integrals
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule45, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by simp [Defined, eval, Interp.real]
  · exact Eventually.of_forall fun w => by simp [rule45, Defined, eval, recEnv, Interp.real]
  · simp only [rule45, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t * (Real.cosh (2 * (env "a" + env "b" * t)))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, Fn.sech]
      left; ring_nf
    have hfun : (fun w => eval Interp.real (recEnv env (rule45.integrals.map (·.1)) Φ "x" w) rule45.result) =
        fun w => w * Real.arctan (Real.tanh (env "a" + env "b" * w)) + -1 * env "b" * Φ "I1" w := by
      funext w; simp [rule45, eval, recEnv, Interp.real]
    have hEF : eval Interp.real (Function.update env "x" t) rule45.body =
        Real.arctan (Real.tanh (env "a" + env "b" * t)) := by
      simp [rule45, eval, Interp.real]
    rw [hfun, hEF]
    have hA := (Real.hasDerivAt_arctan' _).comp t (Toolkit.hasDerivAt_tanh_lin (env "a") (env "b") t)
    refine (((hasDerivAt_id t).mul hA).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [id, one_mul, Function.comp_def]
    rw [Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh (env "a" + env "b" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hcs : Real.cosh (env "a" + env "b" * t) ^ 2 + Real.sinh (env "a" + env "b" * t) ^ 2 ≠ 0 := by positivity
    generalize Real.arctan (Real.tanh (env "a" + env "b" * t)) = AT
    generalize Real.sinh (env "a" + env "b" * t) = S at hcs ⊢
    generalize Real.cosh (env "a" + env "b" * t) = C at hc hcs ⊢
    field_simp
    ring

theorem rule47_real : rule47.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule47.conditions rule47.body rule47.result rule47.integrals
  intro env hc t hF
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule47.body →
      env "a" + env "b" * w ≠ 0 := by
    intro w h; simp [rule47, Defined, eval, Interp.real] at h; exact h
  have hs : Real.sinh (env "a" + env "b" * t) ≠ 0 := fun h => hBody t hF.self_of_nhds (Real.sinh_eq_zero.1 h)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule47, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by simp [Defined, eval, Interp.real]
  · filter_upwards [hF] with w hw
    have := hBody w hw
    simp [rule47, Defined, eval, recEnv, Interp.real, this]
  · simp only [rule47, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t * (Real.cosh (2 * (env "a" + env "b" * t)))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, Fn.sech]
      left; ring_nf
    have hfun : (fun w => eval Interp.real (recEnv env (rule47.integrals.map (·.1)) Φ "x" w) rule47.result) =
        fun w => w * Real.arctan (Fn.coth (env "a" + env "b" * w)) + env "b" * Φ "I1" w := by
      funext w; simp [rule47, eval, recEnv, Interp.real]
    have hEF : eval Interp.real (Function.update env "x" t) rule47.body =
        Real.arctan (Fn.coth (env "a" + env "b" * t)) := by
      simp [rule47, eval, Interp.real]
    rw [hfun, hEF]
    have hA := (Real.hasDerivAt_arctan' _).comp t (Toolkit.hasDerivAt_coth_lin (env "a") (env "b") t hs)
    refine (((hasDerivAt_id t).mul hA).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [id, one_mul, Function.comp_def]
    have hct : Fn.coth (env "a" + env "b" * t) = Real.cosh (env "a" + env "b" * t) / Real.sinh (env "a" + env "b" * t) := by
      have hc : Real.cosh (env "a" + env "b" * t) ≠ 0 := (Real.cosh_pos _).ne'
      simp only [Fn.coth, Real.tanh_eq_sinh_div_cosh]; field_simp
    rw [Real.cosh_two_mul, hct]
    have hcs : Real.cosh (env "a" + env "b" * t) ^ 2 + Real.sinh (env "a" + env "b" * t) ^ 2 ≠ 0 := by positivity
    generalize Real.arctan (Real.cosh (env "a" + env "b" * t) / Real.sinh (env "a" + env "b" * t)) = AT
    generalize Real.sinh (env "a" + env "b" * t) = S at hs hcs ⊢
    generalize Real.cosh (env "a" + env "b" * t) = C at hcs ⊢
    field_simp
    ring

end

end OSR.Rubi.S5_3_7
