module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_6.Lemmas
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_6

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem expFactor_holds (C : Calc I) : rule43_constant.HoldsIn I := by
  refine Toolkit.extract C rule43_constant.conditions Toolkit.Statements.onePower (Toolkit.Statements.expTerm (Toolkit.Statements.linearParts_affine "a" "b"))
    (Toolkit.Statements.expTerm (.var "a")) (by decide)
    (by simp [Toolkit.Statements.onePower, Toolkit.Statements.linearParts_affine, Defined, Ok, Expr.varList, imp_iff_not_or, or_comm]) ?_
  intro env hc t
  have hb := hc (.eq (.var "b") (.int 0)) (by simp [rule43_constant])
  norm_num [Cond.Holds, Defined, eval] at hb
  simp [Toolkit.Statements.expTerm, Toolkit.Statements.linearParts_affine, Defined, eval, hb]

theorem rule43_constant_real : rule43_constant.Holds .real :=
  expFactor_holds Calc.real

theorem rule43_constant_complex : rule43_constant.Holds .complex :=
  expFactor_holds Calc.complex

end

section
open OSR OSR.Calculus

def rule29_nondegenerate : CRule := {rule29 with id := rule29.id ++ "_nondegenerate", conditions := rule29.conditions ++ [.int (Toolkit.Statements.lp50HyperRules_mul (.var "n") (Toolkit.Statements.lp50HyperRules_pow (.int 2) (.int (-1))))]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule29_nondegenerate_real : rule29_nondegenerate.Holds .real := by
  apply SymDeriv.antiderivRec_lin1_def (I:=Interp.real) rule29.body rule29.integrals[0]!.2 (Toolkit.Statements.lp50HyperRules_pow (.var "c") (.var "p")) (by decide)
  intro env gs t source
  have g0 := gs _ (show rule29_nondegenerate.conditions[0]! ∈ rule29_nondegenerate.conditions by simp [rule29_nondegenerate,rule29])
  have gh := gs _ (show rule29_nondegenerate.conditions[2]! ∈ rule29_nondegenerate.conditions by simp [rule29_nondegenerate,rule29])
  norm_num [rule29_nondegenerate,rule29,Defined,eval,Interp.real,Cond.Holds] at gh g0
  obtain ⟨k,hk⟩ := gh
  have ek := (intValue?_eq _ _).1 hk
  have EE : env "d"= -(env "a")^2*(env "c") := by linarith
  rcases hp:intValue? (env "p") with _ | p
  · have hs:=source.self_of_nhds
    simp [rule29_nondegenerate,rule29,Defined,eval,Interp.real,hp] at hs
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [rule29_nondegenerate,rule29,Defined,eval,Interp.real,hm] at hs
  have ep := (intValue?_eq _ _).1 hp
  have hp1 : intValue? (env "p"+env "n"*(1/2))=some (p+k) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hm1 : intValue? (env "p"+ -(env "n"*(1/2)))=some (p-k) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have point (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) rule29.body) :
      (-1<env "a"*z ∧ env "a"*z<1) ∧ (p<0 → env "c"≠0) ∧ (m<0 → z≠0) := by
    norm_num [rule29_nondegenerate,rule29,Defined,eval,Interp.real,hp,hm] at hz
    have hc : p<0 → env "c"≠0 := by intro h zc;rw [EE,zc] at hz;simp [h] at hz
    exact ⟨by tauto,hc,by tauto⟩
  have q := point t source.self_of_nhds
  refine ⟨?_,?_,?_⟩
  · norm_num [rule29_nondegenerate,rule29,Defined,eval,Interp.real,hp]
    exact q.2.1
  · filter_upwards [source] with z hz
    have v := point z hz
    have P : 0<1+env "a"*z := by linarith [v.1.1]
    have M : 0<1+ -(env "a"*z) := by linarith [v.1.2]
    norm_num [rule29_nondegenerate,rule29,Defined,eval,Interp.real,hp,hm,hp1,hm1,P.ne',M.ne']
    exact v.2.2
  · norm_num [rule29_nondegenerate,rule29,Defined,eval,Interp.real,hp,hm,hp1,hm1]
    have val := splitValue p k (t:=t) (a:=env "a") (n:=env "n") (by simpa only [one_div] using ek) EE q.1.1 q.1.2
    linear_combination t^m * val

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem reciprocalOddDerivative (a n t:ℝ) (j m:ℤ) (Φ:ℝ→ℝ) (hn:n=2*(j:ℝ)+1) (ht:t≠0)
    (lo:-1<t⁻¹*a⁻¹) (hi:t⁻¹*a⁻¹<1)
    (s:HasDerivAt Φ ((1+t⁻¹*a⁻¹)^(j+1) / ((t⁻¹)^(m+2)*(1-(t⁻¹*a⁻¹))^j*Real.sqrt (1-(t⁻¹)^2*(a^2)⁻¹))) t⁻¹) :
    HasDerivAt (fun z=> -Φ z⁻¹) (t^m*Real.exp (n*Real.artanh (t⁻¹*a⁻¹))) t := by
  have M : 0<1-t⁻¹*a⁻¹ := by linarith
  have P : 0<1+t⁻¹*a⁻¹ := by linarith
  have S : 0<Real.sqrt (1-(t⁻¹*a⁻¹)^2) := Real.sqrt_pos.mpr (by nlinarith [mul_pos M P])
  apply ((s.comp t (hasDerivAt_inv ht)).neg).congr_deriv
  rw [Toolkit.oddExpValue hn lo hi,show (t⁻¹)^2*(a^2)⁻¹=(t⁻¹*a⁻¹)^2 by simp only [mul_pow,inv_pow]]
  rw [inv_zpow,zpow_add₀ ht]
  norm_num
  field_simp [ht,zpow_ne_zero j M.ne',zpow_ne_zero m ht,S.ne']

theorem rule48_real : rule48.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" rule48.conditions rule48.body rule48.result rule48.integrals rule48.substs
  intro env gs t source
  have g0 := gs _ (show rule48.conditions[0]! ∈ rule48.conditions by simp [rule48])
  norm_num [rule48,Defined,eval,Interp.real,Cond.Holds] at g0
  obtain ⟨j,hj⟩ := g0
  have hn : env "n"=2*(j:ℝ)+1 := by linarith [(intValue?_eq _ _).1 hj]
  have hJ : intValue? ((env "n"+1)*(1/2))=some (j+1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hs:=source.self_of_nhds
  norm_num [rule48,Defined,eval,Interp.real] at hs
  have ht:t≠0 := by tauto
  have hi:t⁻¹*(env "a")⁻¹<1 := by tauto
  have lo:-1<t⁻¹*(env "a")⁻¹ := by tauto
  have cont:Continuous (fun z:ℝ=>z*(env "a")⁻¹) := by fun_prop
  have good := (cont.continuousAt.eventually (Ioo_mem_nhds lo hi)).and
    ((continuousAt_id (x:=t⁻¹)).eventually_ne (inv_ne_zero ht))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j0 hj0
    simp only [rule48,List.mem_singleton] at hj0
    subst j0
    constructor
    · filter_upwards [source] with z hz
      norm_num [rule48,Defined,eval,Interp.real] at hz ⊢
      tauto
    · have E:substAt Interp.real env rule48.substs "x" "I1" t=t⁻¹ := by norm_num [rule48,Defined,eval,Interp.real,substAt]
      rw [E]
      filter_upwards [good] with z G
      obtain ⟨⟨gl,gh⟩,gz⟩:=G
      change z≠0 at gz
      change -1<z*(env "a")⁻¹ at gl
      change z*(env "a")⁻¹<1 at gh
      have P : 0<1+z*(env "a")⁻¹ := by linarith
      have N : 0<1+ -(z*(env "a")⁻¹) := by linarith
      have R : 0<1+ -(z^2*((env "a")⁻¹)^2) := by nlinarith [mul_pos P N]
      rw [inv_pow] at R
      have hA : env "a"≠0 := by tauto
      norm_num [rule48,Defined,eval,Interp.real,hj,hJ,gz,hA,P.ne',N.ne',R.le,R.ne',zpow_ne_zero _ gz,zpow_ne_zero _ N.ne',Real.sqrt_ne_zero'.mpr R]
  · filter_upwards with z
    norm_num [rule48,Defined,eval,Interp.real,substEnv]
  · have sr := slopes _ (show rule48.integrals[0]! ∈ rule48.integrals by simp [rule48])
    norm_num [rule48,Defined,eval,Interp.real,substAt,substEnv,hj,hJ] at sr ⊢
    have result := reciprocalOddDerivative (env "a") (env "n") t j 0 (Φ "I1") hn ht lo hi (by
      simpa only [sub_eq_add_neg,div_eq_mul_inv,mul_inv_rev,inv_pow,inv_zpow,inv_inv,neg_mul,zero_add,zpow_ofNat] using sr)
    simpa only [zpow_zero,one_mul,Function.comp_apply] using result

theorem rule49_real : rule49.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" rule49.conditions rule49.body rule49.result rule49.integrals rule49.substs
  intro env gs t source
  have g0 := gs _ (show rule49.conditions[0]! ∈ rule49.conditions by simp [rule49])
  norm_num [rule49,Defined,eval,Interp.real,Cond.Holds] at g0
  obtain ⟨j,hj⟩ := g0
  have hn : env "n"=2*(j:ℝ)+1 := by linarith [(intValue?_eq _ _).1 hj]
  have hJ : intValue? ((env "n"+1)*(1/2))=some (j+1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  obtain ⟨m,hm⟩ := (gs _ (show Cond.int (.var "m") ∈ rule49.conditions by simp [rule49])).2
  change intValue? (env "m")=some m at hm
  have hm2 : intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by push_cast;linarith [(intValue?_eq _ _).1 hm])
  have hs:=source.self_of_nhds
  norm_num [rule49,Defined,eval,Interp.real,hm,hm2] at hs
  have ht:t≠0 := by tauto
  have hi:t⁻¹*(env "a")⁻¹<1 := by tauto
  have lo:-1<t⁻¹*(env "a")⁻¹ := by tauto
  have cont:Continuous (fun z:ℝ=>z*(env "a")⁻¹) := by fun_prop
  have good := (cont.continuousAt.eventually (Ioo_mem_nhds lo hi)).and
    ((continuousAt_id (x:=t⁻¹)).eventually_ne (inv_ne_zero ht))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j0 hj0
    simp only [rule49,List.mem_singleton] at hj0
    subst j0
    constructor
    · filter_upwards [source] with z hz
      norm_num [rule49,Defined,eval,Interp.real,hm,hm2] at hz ⊢
      tauto
    · have E:substAt Interp.real env rule49.substs "x" "I1" t=t⁻¹ := by norm_num [rule49,Defined,eval,Interp.real,substAt]
      rw [E]
      filter_upwards [good] with z G
      obtain ⟨⟨gl,gh⟩,gz⟩:=G
      change z≠0 at gz
      change -1<z*(env "a")⁻¹ at gl
      change z*(env "a")⁻¹<1 at gh
      have P : 0<1+z*(env "a")⁻¹ := by linarith
      have N : 0<1+ -(z*(env "a")⁻¹) := by linarith
      have R : 0<1+ -(z^2*((env "a")⁻¹)^2) := by nlinarith [mul_pos P N]
      rw [inv_pow] at R
      have hA : env "a"≠0 := by tauto
      norm_num [rule49,Defined,eval,Interp.real,hm,hm2,hj,hJ,gz,hA,P.ne',N.ne',R.le,R.ne',zpow_ne_zero _ gz,zpow_ne_zero _ N.ne',Real.sqrt_ne_zero'.mpr R]
  · filter_upwards with z
    norm_num [rule49,Defined,eval,Interp.real,substEnv]
  · have sr := slopes _ (show rule49.integrals[0]! ∈ rule49.integrals by simp [rule49])
    norm_num [rule49,Defined,eval,Interp.real,substAt,substEnv,hj,hJ,hm,hm2] at sr ⊢
    simp only [show (-2 + -m) = -(m+2) by omega,zpow_neg,inv_inv] at sr
    have result := reciprocalOddDerivative (env "a") (env "n") t j m (Φ "I1") hn ht lo hi (by
      simpa only [sub_eq_add_neg,div_eq_mul_inv,mul_inv_rev,inv_pow,inv_zpow,inv_inv,neg_mul] using sr)
    simpa only [Function.comp_apply] using result

end

section
attribute [local simp] _root_.OSR.Toolkit.notNegHalf _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.notHalf _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule29_counterexample_real : ¬ rule29.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" rule29.conditions rule29.body rule29.result rule29.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) oddAt 1
  · norm_num [rule29,Cond.Holds,Defined,eval,Interp.real,oddAt]
  · filter_upwards with z
    norm_num [rule29,Defined,eval,Interp.real,oddAt]
  · refine ⟨rule29.integrals[0]!, by simp [rule29], ?_⟩
    norm_num [rule29,Defined,eval,Interp.real,substAt,oddAt]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with a = 3 (other metavariables 0) the conditions hold and the integrand is defined near x = 1.0, but a residual integrand is not defined at x = 1.0 (Lean theorem OSR.Lp53RefR5.r27_counterexample_real). -/
theorem rule46_counterexample_real : ¬ rule46.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule46.conditions rule46.body rule46.result rule46.integrals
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
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" then (3 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule46, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule46, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule46, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [rule46, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem atanhSq_step (I : Interp K) : WeightedStep I rule36.conditions rule36.body rule36.integrals[0].2 _root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs rule36.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have rel := gs rule36.conditions[0] (by exact List.getElem_mem ..)
  project [rule36,Cond.Holds,Defined,eval,two] at rel
  have dbl : I.toInt? (2*env "p")=some (2*j) := (I.toInt?_eq ..).2 (by rw [(I.toInt?_eq ..).1 hj];push_cast;ring)
  project [rule36,_root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff,weightedEnv,Defined,eval,two,neg,hj,dbl] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*(x^2)⁻¹ = env "d"*(1 + -(env "a"^2*x^2))/(x^2) := by
    field_simp [hx]
    linear_combination x^2*rel
  have law := Toolkit.lp55AngleProofs_factor _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  have D := fun (h : j<0) => (law.1 h).1
  have X2 := zpow_ne_zero (2*j) hx
  have xx : (x^2)^j = x^(2*j) := by rw [zpow_mul]; norm_num
  rw [xx] at law
  refine ⟨D,?_,?_⟩
  · exact by have angle := src.2; grind
  · rw [law.2]
    ring

theorem rule36_real : rule36.Holds .real := scaled (by decide) (atanhSq_step .real)

theorem rule36_complex : rule36.Holds .complex := scaled (by decide) (atanhSq_step .complex)

end

section
open OSR OSR.Calculus Filter Topology

/-- Under any additional guards, a single admissible source neighbourhood
is enough to refute the real projection of this recurrence. -/
theorem coth_no_active_repair (guards : List Cond) (env : String → ℝ) (t : ℝ)
    (hg : ∀ g ∈ guards, g.Holds .real env)
    (hs : ∀ᶠ x in 𝓝 t, Defined .real (Function.update env "x" x) rule47.body) :
    ¬ AntiderivRecHolds .real "x" guards rule47.body rule47.result rule47.integrals := by
  apply not_antiderivRecHolds_integrand env t hg hs
  exact ⟨_,List.Mem.head _,Toolkit.coth_domains_disjoint env t hs.self_of_nhds⟩

/-- counterexample: Every point in the real source domain is outside the domain of the residual artanh. Additional guards cannot yield an active real repair. -/
theorem rule47_counterexample_real : ¬ rule47.Holds .real := by
  let env : String → ℝ := fun s => if s="n" ∨ s="a" then 2 else 1
  apply coth_no_active_repair rule47.conditions env 1
  · norm_num [rule47,env,Cond.Holds,Defined,eval,Interp.real,Toolkit.intValue_real_neg_one,intValue?_eq]
    exact ⟨1,by norm_num⟩
  · filter_upwards [lt_mem_nhds (show (1/2:ℝ)<1 by norm_num)] with x hx
    have hz : 1 < 2*x := by linarith
    have hp : 0 < 2*x := by linarith
    have lo := inv_pos.mpr hp
    have hi : (2*x)⁻¹ < 1 := by rw [← one_div,div_lt_iff₀ hp]; linarith
    have bounds : 2*x ≠ 0 ∧ -1 < (2*x)⁻¹ ∧ (2*x)⁻¹ < 1 := ⟨hp.ne',by linarith,hi⟩
    simpa [rule47,env,Defined,eval,Interp.real,Toolkit.intValue_real_neg_one] using bounds

/-- With ordinary real powers the affine exponential factor is valid for
every real exponent on the real artanh domain. -/
theorem exp_artanh_rpow (z n : ℝ) (h : -1 < z ∧ z < 1) :
    Real.exp (n*Real.artanh z) = (1+z)^(n/2) / (1-z)^(n/2) := by
  have hp : 0 < 1+z := by linarith [h.1]
  have hm : 0 < 1-z := by linarith [h.2]
  rw [Real.artanh_eq_half_log ⟨h.1.le,h.2.le⟩, Real.log_div hp.ne' hm.ne',
    Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hm, ← Real.exp_sub]
  congr 1
  ring

end

section
open OSR OSR.Calculus Filter Topology

/-- A defined residual forces the source parameter n/2 to be integral,
regardless of the affine phase or the weight. -/
theorem exponent_necessary (r : CRule) (hr : r = Toolkit.atanhExp ∨ r = Toolkit.weightedAtanhExp)
    (env : String → ℝ) (x : ℝ)
    (hd : Defined .real (Function.update env "x" x) r.integrals[0]!.2) :
    ∃ j : ℤ, env "n" * 2⁻¹ = (j:ℝ) := by
  rcases hr with h|h <;> subst r <;>
    simp [Toolkit.atanhExp,Toolkit.weightedAtanhExp, Defined, eval, Interp.real,Toolkit.intValue_real_neg_one] at hd <;>
    grind only [intValue?_eq]

def exampleEnv (n : ℝ) (s : String) : ℝ :=
  if s="n" then n else if s="d" ∨ s="m" then 1 else 0

theorem false_real (r : CRule) (hr : r = Toolkit.atanhExp ∨ r = Toolkit.weightedAtanhExp) :
    ¬ AntiderivRecHolds .real r.x r.conditions r.body r.result r.integrals := by
  apply not_antiderivRecHolds_integrand (exampleEnv 1) (0:ℝ)
  · rcases hr with h|h <;> subst r <;> simp [Toolkit.atanhExp,Toolkit.weightedAtanhExp]
  · apply Filter.Eventually.of_forall
    intro x
    rcases hr with h|h <;> subst r <;>
      norm_num [Toolkit.atanhExp,Toolkit.weightedAtanhExp,Defined,eval,Interp.real,exampleEnv,Toolkit.intValue_real_one]
  · refine ⟨r.integrals[0]!,?_,?_⟩
    · rcases hr with h|h <;> subst r <;> exact List.Mem.head _
    · have hvar : r.x = "x" := by rcases hr with h|h <;> subst r <;> rfl
      rw [hvar]
      intro hd
      obtain ⟨j,hj⟩ := exponent_necessary r hr _ _ hd
      norm_num [exampleEnv] at hj
      have low : (0:ℝ) < (j:ℝ) := by linarith
      have high : (j:ℝ) < 1 := by linarith
      have low' : 0 < j := by exact_mod_cast low
      have high' : j < 1 := by exact_mod_cast high
      omega

/-- counterexample: The strict integer-power interpreter rejects n/2 at n=1 although the source exponential is defined. -/
theorem rule41_counterexample_real : ¬ rule41.Holds .real := by
  show ¬ Toolkit.atanhExp.Holds .real
  exact false_real _ (Or.inl rfl)

/-- counterexample: The weight can equal one everywhere; the residual still requires integral n/2. -/
theorem rule43_counterexample_real : ¬ rule43.Holds .real := by
  show ¬ Toolkit.weightedAtanhExp.Holds .real
  exact false_real _ (Or.inr rfl)

end

section
open OSR OSR.Calculus

def rule33_nondegenerate : CRule := {Toolkit.quadraticAtanh with
  id := Toolkit.quadraticAtanh.id ++ "_nondegenerate"
  conditions := Toolkit.quadraticAtanh.conditions ++ [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]}

end

section
open OSR OSR.Calculus

def rule41_nondegenerate : CRule := {Toolkit.atanhExp with
  id := Toolkit.atanhExp.id ++ "_nondegenerate"
  conditions := Toolkit.atanhExp.conditions ++ [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]}

def rule43_nondegenerate : CRule := {Toolkit.weightedAtanhExp with
  id := Toolkit.weightedAtanhExp.id ++ "_nondegenerate"
  conditions := Toolkit.weightedAtanhExp.conditions ++ [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

theorem step (r : CRule) (hr : r = rule41_nondegenerate ∨ r = rule43_nondegenerate) :
    WeightedStep Interp.real r.conditions r.body r.integrals[0]!.2 (.int 1) := by
  intro env guards x u src
  have hg := guards (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))
    (by rcases hr with h|h <;> subst r <;> exact List.Mem.head _)
  simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one] at hg
  obtain ⟨j,hj⟩ := hg
  have hz : -1 < env "c"*(env "a"+env "b"*x) ∧ env "c"*(env "a"+env "b"*x) < 1 := by
    rcases hr with h|h <;> subst r <;>
      simp [rule41_nondegenerate,Toolkit.atanhExp,rule43_nondegenerate,Toolkit.weightedAtanhExp,
        Defined,eval,Interp.real,weightedEnv] at src <;> tauto
  obtain ⟨hp,hm,he⟩ := Toolkit.atanh_core _ _ _ _ _ j ((intValue?_eq ..).1 hj) hz
  have hmj := zpow_ne_zero j hm
  simp only [neg_mul, mul_assoc] at hp hm hmj he
  rcases hr with h|h <;> subst r <;>
    simp [rule41_nondegenerate,Toolkit.atanhExp,rule43_nondegenerate,Toolkit.weightedAtanhExp,
      Defined,eval,Interp.real,weightedEnv,Toolkit.intValue_real_neg_one,hj,hp,hm,hmj,he,mul_assoc] at src ⊢
  all_goals tauto

theorem rule41_nondegenerate_real : rule41_nondegenerate.Holds .real :=
  single (step _ (Or.inl rfl))

theorem rule43_nondegenerate_real : rule43_nondegenerate.Holds .real :=
  single (step _ (Or.inr rfl))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

theorem quadratic_step : WeightedStep .real rule33_nondegenerate.conditions
    rule33_nondegenerate.body rule33_nondegenerate.integrals[0]!.2 Toolkit.lp56Quadratic_coeff := by
  intro env gs x u src
  have rel := gs rule33_nondegenerate.conditions[0] (List.getElem_mem ..)
  have hg := gs rule33_nondegenerate.conditions[2] (List.getElem_mem ..)
  simp [rule33_nondegenerate,Toolkit.quadraticAtanh,Cond.Holds,Defined,eval,Interp.real] at rel hg
  obtain ⟨j,hj⟩ := hg
  simp [rule33_nondegenerate,Toolkit.quadraticAtanh,weightedEnv,Defined,eval,Interp.real] at src
  obtain ⟨⟨k,hk,hkn⟩,hz⟩ := src
  have hP := (intValue?_eq ..).1 hk
  have hN := (intValue?_eq ..).1 hj
  have plus : intValue? (env "p" + env "n"*2⁻¹) = some (k+j) :=
    (intValue?_eq ..).2 (by rw [hP,hN];push_cast;rfl)
  have minus : intValue? (env "p" + -(env "n"*2⁻¹)) = some (k-j) :=
    (intValue?_eq ..).2 (by rw [hP,hN];push_cast;ring)
  have hC : k<0 → env "c" ≠ 0 := by
    intro h hc
    have dd : env "d" = 0 := by simpa [hc] using rel
    exact hkn h (by simp [hc,dd])
  have hp : 1+env "a"*x ≠ 0 := by linarith [hz.1]
  have hm : 1+ -(env "a"*x) ≠ 0 := by linarith [hz.2]
  have val := Toolkit.lp56Quadratic_factor _ _ _ _ _ k j rel hN hz
  simp only [neg_mul] at val
  simp [rule33_nondegenerate,Toolkit.quadraticAtanh,weightedEnv,Defined,eval,Interp.real,
    hk,plus,minus,hp,hm]
  refine ⟨hC,?_⟩
  linear_combination u * val

theorem rule33_nondegenerate_real : rule33_nondegenerate.Holds .real :=
  scaled (by decide) quadratic_step

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- A defined source supplies integral p, and a defined residual supplies
integral p+n/2. Their difference gives the added guard. -/
theorem quadratic_exponent_necessary (env : String → ℝ) (x : ℝ)
    (hs : Defined .real (Function.update env "x" x) Toolkit.quadraticAtanh.body)
    (hr : Defined .real (Function.update env "x" x) Toolkit.quadraticAtanh.integrals[0]!.2) :
    ∃ k : ℤ, env "n"*2⁻¹ = (k:ℝ) := by
  simp [Toolkit.quadraticAtanh,Defined,eval,Interp.real] at hs hr
  obtain ⟨⟨j,hj,_⟩,_⟩ := hs
  obtain ⟨_,⟨l,hl,_⟩⟩ := hr
  refine ⟨l-j,?_⟩
  have hp := (intValue?_eq ..).1 hj
  have hsum := (intValue?_eq ..).1 hl
  push_cast
  linarith

/-- counterexample: The strict integer-power interpreter rejects the half-integer residual exponents at n=1, p=1. -/
theorem rule33_counterexample_real : ¬ rule33.Holds .real := by
  show ¬ Toolkit.quadraticAtanh.Holds .real
  apply not_antiderivRecHolds_integrand (Toolkit.lp56QuadraticDomain_sample 1) (0:ℝ)
  · norm_num [Toolkit.quadraticAtanh,Toolkit.lp56QuadraticDomain_sample,Cond.Holds,Defined,eval,Interp.real]
  · exact .of_forall fun x => by
      norm_num [Toolkit.quadraticAtanh,Toolkit.lp56QuadraticDomain_sample,Defined,eval,Interp.real]
  · refine ⟨Toolkit.quadraticAtanh.integrals[0]!, List.Mem.head _,?_⟩
    intro hd
    have hs : Defined .real (Function.update (Toolkit.lp56QuadraticDomain_sample 1) "x" 0) Toolkit.quadraticAtanh.body := by
      norm_num [Toolkit.quadraticAtanh,Toolkit.lp56QuadraticDomain_sample,Defined,eval,Interp.real]
    obtain ⟨j,hj⟩ := quadratic_exponent_necessary _ _ hs hd
    norm_num [Toolkit.lp56QuadraticDomain_sample] at hj
    have low : (0:ℝ) < (j:ℝ) := by linarith
    have high : (j:ℝ) < 1 := by linarith
    have low' : 0 < j := by exact_mod_cast low
    have high' : j < 1 := by exact_mod_cast high
    omega

theorem quadratic_active :
    ∃ env : String → ℝ, (∀ g ∈ rule33_nondegenerate.conditions, g.Holds .real env) ∧
        (∀ᶠ x in 𝓝 (0:ℝ), Defined .real (Function.update env "x" x) Toolkit.quadraticAtanh.body) ∧
        eval .real (Function.update env "x" 0) Toolkit.quadraticAtanh.body ≠ 0 := by
  refine ⟨Toolkit.lp56QuadraticDomain_sample 2,?_,Filter.Eventually.of_forall fun x => ?_,?_⟩ <;>
    norm_num [rule33_nondegenerate,Toolkit.quadraticAtanh,Toolkit.lp56QuadraticDomain_sample,Cond.Holds,Defined,eval,Interp.real]

end

section
open OSR OSR.Calculus

def rule44_nondegenerate : CRule := {Toolkit.shiftedAtanh with
  id := Toolkit.shiftedAtanh.id ++ "_nondegenerate"
  conditions := Toolkit.shiftedAtanh.conditions ++ [
    .ne Toolkit.constantDenom (.int 0), .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    Toolkit.coefficientGuard]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

theorem shift_step : WeightedStep .real rule44_nondegenerate.conditions
    rule44_nondegenerate.body rule44_nondegenerate.integrals[0]!.2 Toolkit.lp56Shift_coeff := by
  intro env gs x u src
  have he := gs rule44_nondegenerate.conditions[1] (List.getElem_mem ..)
  have hq := gs rule44_nondegenerate.conditions[3] (List.getElem_mem ..)
  have hg := gs rule44_nondegenerate.conditions[4] (List.getElem_mem ..)
  have hd := gs rule44_nondegenerate.conditions[5] (List.getElem_mem ..)
  simp [rule44_nondegenerate,Toolkit.shiftedAtanh,Toolkit.constantDenom,Toolkit.coefficientGuard,Cond.Holds,Defined,eval,Interp.real] at he hq hg hd
  obtain ⟨j,hj⟩ := hg
  simp [rule44_nondegenerate,Toolkit.shiftedAtanh,weightedEnv,Defined,eval,Interp.real] at src
  obtain ⟨⟨k,hk,hkn⟩,hz⟩ := src
  have hP := (intValue?_eq ..).1 hk
  have hN := (intValue?_eq ..).1 hj
  have plus : intValue? (env "p" + env "n"*2⁻¹) = some (k+j) :=
    (intValue?_eq ..).2 (by rw [hP,hN];push_cast;rfl)
  have minus : intValue? (env "p" + -(env "n"*2⁻¹)) = some (k-j) :=
    (intValue?_eq ..).2 (by rw [hP,hN];push_cast;ring)
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"; let e := env "e"
  let Q := 1 + -(a^2); let P := c+d*x+e*x^2; let D := c*Q⁻¹
  let M := 1 + -a + -(b*x); let U := 1+a+b*x
  have qNZ : Q≠0 := hq
  have fac : k=0 ∨ P=D*M*U := by
    rcases hd with h|h
    · left; exact_mod_cast hP.symm.trans h
    · right
      change Q*d+2*a*b*c=0 at h
      change b^2*c+e*Q=0 at he
      change P=c*Q⁻¹*M*U
      field_simp [qNZ]
      dsimp [P,M,U]
      linear_combination x*h + x^2*he
  obtain ⟨hD,law⟩ := Toolkit.powerFactor P D M U k fac hkn
  have hm : M≠0 := by dsimp [M,a,b];linarith [hz.2]
  have hp : U≠0 := by dsimp [U,a,b];linarith [hz.1]
  have hU : 1+(a+b*x)=U := by dsimp [U];ring
  have hM : 1-(a+b*x)=M := by dsimp [M];ring
  have ex := Toolkit.evenExpArtanh hN hz.1 hz.2
  change Real.exp (env "n"*Real.artanh (a+b*x)) = _ at ex
  rw [hU,hM] at ex
  simp [rule44_nondegenerate,Toolkit.shiftedAtanh,Toolkit.constantDenom,weightedEnv,Defined,eval,Interp.real,
    hk,plus,minus,hq,show 1 + -env "a" + -(env "b"*x) ≠ 0 from hm,
    show 1+env "a"+env "b"*x ≠ 0 from hp]
  refine ⟨fun hk hc => hD hk (by simp [D,c,hc]),?_⟩
  change u*P^k*Real.exp (env "n"*Real.artanh (a+b*x))=D^k*(u*M^(k-j)*U^(k+j))
  rw [ex,law,zpow_add₀ hp,zpow_sub₀ hm,div_eq_mul_inv]
  ring

theorem rule44_nondegenerate_real : rule44_nondegenerate.Holds .real := scaled (by decide) shift_step

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem shift_exponent_necessary (env : String → ℝ) (x : ℝ)
    (hs : Defined .real (Function.update env "x" x) Toolkit.shiftedAtanh.body)
    (hr : Defined .real (Function.update env "x" x) Toolkit.shiftedAtanh.integrals[0]!.2) :
    ∃ k : ℤ, env "n"*2⁻¹ = (k:ℝ) := by
  simp [Toolkit.shiftedAtanh,Defined,eval,Interp.real] at hs hr
  obtain ⟨⟨j,hj,_⟩,_⟩ := hs
  obtain ⟨_,⟨l,hl,_⟩⟩ := hr
  refine ⟨l-j,?_⟩
  have hp := (intValue?_eq ..).1 hj
  have hsum := (intValue?_eq ..).1 hl
  push_cast
  linarith

theorem shift_denominator_necessary (env : String → ℝ)
    (hr : Defined .real env Toolkit.shiftedAtanh.result) : 1 + -(env "a" ^ 2) ≠ 0 := by
  simp [Toolkit.shiftedAtanh,Defined,eval,Interp.real] at hr
  exact hr.1

/-- All source conditions, plus the nonzero divisor and even-exponent guards,
hold at this assignment. The coefficient repair is independently necessary. -/
theorem shift_slope_witness :
    ¬ AntiderivRecHolds .real "x" (Toolkit.shiftedAtanh.conditions ++ [
      .ne Toolkit.constantDenom (.int 0), .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))])
      Toolkit.shiftedAtanh.body Toolkit.shiftedAtanh.result Toolkit.shiftedAtanh.integrals := by
  intro h
  have guard : ∀ g ∈ (Toolkit.shiftedAtanh.conditions ++ [
      .ne Toolkit.constantDenom (.int 0), .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]),
      g.Holds .real (Toolkit.setting 1) := by
    norm_num [Toolkit.shiftedAtanh,Toolkit.constantDenom,Cond.Holds,Defined,eval,Interp.real,Toolkit.setting]
  have src : ∀ᶠ x in 𝓝 (1:ℝ), Defined .real (Function.update (Toolkit.setting 1) "x" x) Toolkit.shiftedAtanh.body :=
    .of_forall fun x => by norm_num [Toolkit.shiftedAtanh,Defined,eval,Interp.real,Toolkit.setting]
  have hz : intValue? (0:ℝ) = some 0 := (intValue?_eq ..).2 (by norm_num)
  let φ : String → ℝ → ℝ := fun _ x => x
  have hφ : ∀ i ∈ Toolkit.shiftedAtanh.integrals, HasDerivAt (φ i.1)
      (eval .real (Function.update (Toolkit.setting 1) "x" 1) i.2) 1 := by
    intro i hi
    obtain rfl : i=Toolkit.shiftedAtanh.integrals[0]! := by simpa [Toolkit.shiftedAtanh] using hi
    convert hasDerivAt_id' (1:ℝ) using 1
    norm_num [Toolkit.shiftedAtanh,eval,Interp.real,Toolkit.setting,φ,hz]
  have he := ((h _ guard 1 src).2 φ hφ).2

  have bad : HasDerivAt (fun x : ℝ => x) 2 1 := by
    convert he using 1 <;> norm_num [Toolkit.shiftedAtanh,eval,Interp.real,Toolkit.setting,φ,recEnv]
  have := bad.unique (hasDerivAt_id' (1:ℝ))
  norm_num at this

/-- counterexample: The printed guards allow a=b=e=0, c=d=p=u=1, n=2. At x=1 the required derivative is 2 and the residual gives 1. -/
theorem rule44_counterexample_real : ¬ rule44.Holds .real := by
  show ¬ Toolkit.shiftedAtanh.Holds .real
  intro h
  apply shift_slope_witness
  intro env guards x src
  exact h env (fun g hg => guards g (List.mem_append_left _ hg)) x src

theorem shift_active :
    ∃ env : String → ℝ, (∀ g ∈ rule44_nondegenerate.conditions, g.Holds .real env) ∧
        (∀ᶠ x in 𝓝 (0:ℝ), Defined .real (Function.update env "x" x) Toolkit.shiftedAtanh.body) ∧
        eval .real (Function.update env "x" 0) Toolkit.shiftedAtanh.body ≠ 0 := by
  refine ⟨Toolkit.setting 0,?_,Filter.Eventually.of_forall fun x => ?_,?_⟩ <;>
    norm_num [rule44_nondegenerate,Toolkit.shiftedAtanh,Toolkit.constantDenom,Toolkit.coefficientGuard,Toolkit.setting,Cond.Holds,Defined,eval,Interp.real]

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and a residual integrand is undefined there (Lean theorem OSR.Lp64Cx1.r27_counterexample_complex). -/
theorem rule46_counterexample_complex : ¬ rule46.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule46.conditions rule46.body rule46.result rule46.integrals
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
  refine not_antiderivRecHolds_integrand (fun s => if s = "a" then (3 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (3 : ℂ) else 0) (1 : ℂ) rule46.body (by simp [rule46, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule46, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done)))) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule46, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp [rule46, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.complexSqrt_eq_zero, Toolkit.complexSqrt_one, Toolkit.complexSin_one, Toolkit.complexCos_one, Toolkit.complexSqrt_two, Toolkit.complexSqrt_inv_two, Toolkit.complexSin_two, Toolkit.complexCos_two, Toolkit.complexSqrt_three, Toolkit.complexSqrt_inv_three, Toolkit.complexSin_three, Toolkit.complexCos_three, Toolkit.complexSqrt_four, Toolkit.complexSqrt_inv_four, Toolkit.complexSin_four, Toolkit.complexCos_four, Toolkit.complexSqrt_five, Toolkit.complexSqrt_inv_five, Toolkit.complexSin_five, Toolkit.complexCos_five, Toolkit.complexSqrt_six, Toolkit.complexSqrt_inv_six, Toolkit.complexSin_six, Toolkit.complexCos_six, Toolkit.complexSqrt_seven, Toolkit.complexSqrt_inv_seven, Toolkit.complexSin_seven, Toolkit.complexCos_seven, Toolkit.complexSqrt_eight, Toolkit.complexSqrt_inv_eight, Toolkit.complexSin_eight, Toolkit.complexCos_eight, Toolkit.complexSqrt_nine, Toolkit.complexSqrt_inv_nine, Toolkit.complexSin_nine, Toolkit.complexCos_nine, Toolkit.complexSqrt_ten, Toolkit.complexSqrt_inv_ten, Toolkit.complexSin_ten, Toolkit.complexCos_ten, Toolkit.complexSqrt_eleven, Toolkit.complexSqrt_inv_eleven, Toolkit.complexSin_eleven, Toolkit.complexCos_eleven, Toolkit.complexSqrt_twelve, Toolkit.complexSqrt_inv_twelve, Toolkit.complexSin_twelve, Toolkit.complexCos_twelve, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open Calculus

def rule42_exponential : CRule := { Toolkit.rubi733er40 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 0) (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z (-1))), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 1) (Toolkit.Statements.Helpers.integrationBounds_v "n"))] }

def rule42 : CRule := { Toolkit.rubi736r40 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 0) (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z (-1))), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 1) (Toolkit.Statements.Helpers.integrationBounds_v "n"))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_four _root_.OSR.Toolkit.iv5 _root_.OSR.Toolkit.iv6 _root_.OSR.Toolkit.iv7 _root_.OSR.Toolkit.iv8 _root_.OSR.Toolkit.iv9 _root_.OSR.Toolkit.iv10 _root_.OSR.Toolkit.iv11 _root_.OSR.Toolkit.iv12 _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_three _root_.OSR.Toolkit.intValue_neg_four _root_.OSR.Toolkit.intValue_neg_five _root_.OSR.Toolkit.intValue_neg_six _root_.OSR.Toolkit.intValue_neg_seven _root_.OSR.Toolkit.intValue_neg_eight _root_.OSR.Toolkit.intValue_neg_nine _root_.OSR.Toolkit.intValue_neg_ten _root_.OSR.Toolkit.intValue_neg_eleven _root_.OSR.Toolkit.intValue_neg_twelve _root_.OSR.Toolkit.intValue_ofNat _root_.OSR.Toolkit.intValue_neg_ofNat
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule42_exponential_counterexample_real : ¬ rule42_exponential.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule42_exponential.conditions rule42_exponential.body rule42_exponential.result rule42_exponential.integrals rule42_exponential.substs
  refine not_antiderivSubstHolds_integrand (fun s => if s = "m" then (-3 : ℝ) else 0) (1 : ℝ) ?_ (by
    filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
    obtain ⟨h1, h2⟩ := hw
    try simp [rule42_exponential, Toolkit.rubi733er40, Defined, eval, Interp.real]
    repeat' constructor
    all_goals first | positivity | linarith | nlinarith [h1, h2] | exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])).ne' | norm_num) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule42_exponential, Toolkit.rubi733er40, Cond.Holds, Defined, eval, Interp.real] <;> norm_num <;> positivity
  · simp [rule42_exponential, Toolkit.rubi733er40, Defined, eval, Interp.real, substAt, List.lookup] <;> norm_num <;> positivity

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule42_counterexample_real : ¬ rule42.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" rule42.conditions rule42.body rule42.result rule42.integrals rule42.substs
  refine not_antiderivSubstHolds_integrand (fun s => if s = "m" then (-3 : ℝ) else 0) (1 : ℝ) ?_ (by
    filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
    obtain ⟨h1, h2⟩ := hw
    try simp [rule42, Toolkit.rubi736r40, Defined, eval, Interp.real]
    repeat' constructor
    all_goals first | positivity | linarith | nlinarith [h1, h2] | exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])).ne' | norm_num) ⟨_, List.mem_cons_self, ?_⟩
  · simp [rule42, Toolkit.rubi736r40, Cond.Holds, Defined, eval, Interp.real] <;> norm_num <;> positivity
  · simp [rule42, Toolkit.rubi736r40, Defined, eval, Interp.real, substAt, List.lookup] <;> norm_num <;> positivity

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.6 #29: rewriting as another integral. -/
theorem atanhWeightedExpSplitNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I)
  (K : PowerCalc I P)
    (ae : Toolkit.ArtanhExp I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule29_nondegenerate.conditions
      rule29_nondegenerate.body
        rule29_nondegenerate.result
      rule29_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule29_nondegenerate, rule29, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hio1, hi1⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hae := fun x (hp : P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) p)
    (ha : I.fnDefined Op1.arctanh (a * x)) =>
    ae.split (c) (a * x) p (n * 2⁻¹) ha (by rwa [show (c) * (1 + -((a * x) ^ 2)) = c +
      (-(a ^ 2 * c)) * x ^ 2 by ring])
  have hm : ∀ᶠ x in 𝓝 t, P.powDefined (1 + -(a * x)) (p + -(n * 2⁻¹)) := (hbb.and hbc).mono fun x h
    => by
    have h := (hae x h.1 h.2).1
    rwa [show 1 + -(a * x) = 1 + -(a * x) by ring] at h
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (1 + a * x) (p + n * 2⁻¹) := (hbb.and hbc).mono fun x h => by
    have h := (hae x h.1 h.2).2.1
    rwa [show 1 + (a * x) = 1 + a * x by ring] at h
  have hc := (hae t hbb.self_of_nhds hbc.self_of_nhds).2.2.1
  have hr := (hae t hbb.self_of_nhds hbc.self_of_nhds).2.2.2
  rw [show 2 * (n * 2⁻¹) = n by ring, show (c) * (1 + -((a * t) ^ 2)) = c + (-(a ^ 2 * c)) * t ^ 2
    by ring,
    show 1 + -(a * t) = 1 + -(a * t) by ring, show 1 + (a * t) = 1 + a * t by ring] at hr
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  linear_combination -P.pow t m * hr

theorem rule29_nondegenerate_fractional_real : rule29_nondegenerate.HoldsF
  .real :=
  atanhWeightedExpSplitNondeg_holdsF Interp.real PowerExt.real PowerCalc.real _root_.OSR.Rubi.Section7.ArtanhExp.real
    InvCalc.real

/-- 7.3.6 #33: rewriting as another integral. -/
theorem quadraticAtanhGuarded_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ae : Toolkit.ArtanhExp I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions
      rule33_nondegenerate.body rule33_nondegenerate.result
      rule33_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule33_nondegenerate, Toolkit.quadraticAtanh, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hio1, hi1⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hae := fun x (hp : P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) p)
    (ha : I.fnDefined Op1.arctanh (a * x)) =>
    ae.split (c) (a * x) p (n * 2⁻¹) ha (by rwa [show (c) * (1 + -((a * x) ^ 2)) = c +
      (-(a ^ 2 * c)) * x ^ 2 by ring])
  have hm : ∀ᶠ x in 𝓝 t, P.powDefined (1 + -(a * x)) (p + -(n * 2⁻¹)) := (hba.and hbb).mono fun x h
    => by
    have h := (hae x h.1 h.2).1
    rwa [show 1 + -(a * x) = 1 + -(a * x) by ring] at h
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (1 + a * x) (p + n * 2⁻¹) := (hba.and hbb).mono fun x h => by
    have h := (hae x h.1 h.2).2.1
    rwa [show 1 + (a * x) = 1 + a * x by ring] at h
  have hc := (hae t hba.self_of_nhds hbb.self_of_nhds).2.2.1
  have hr := (hae t hba.self_of_nhds hbb.self_of_nhds).2.2.2
  rw [show 2 * (n * 2⁻¹) = n by ring, show (c) * (1 + -((a * t) ^ 2)) = c + (-(a ^ 2 * c)) * t ^ 2
    by ring,
    show 1 + -(a * t) = 1 + -(a * t) by ring, show 1 + (a * t) = 1 + a * t by ring] at hr
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  linear_combination -u * hr

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real :=
  quadraticAtanhGuarded_holdsF Interp.real PowerExt.real PowerCalc.real _root_.OSR.Rubi.Section7.ArtanhExp.real InvCalc.real

/-- 7.3.6 #43: rewriting as another integral. -/
theorem weightedAtanhExpGuarded_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ae : Toolkit.ArtanhExp I P) (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule43_nondegenerate.conditions
      rule43_nondegenerate.body rule43_nondegenerate.result
      rule43_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule43_nondegenerate, Toolkit.weightedAtanhExp, CondF, DefinedF, evalF, recEnv]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hi1 := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * (a + b * x)) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * (a + b * x)) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hae := fun x (ha : I.fnDefined Op1.arctanh (c * (a + b * x))) =>
    ae.int (c * (a + b * x)) (n * 2⁻¹) ha
  have he1 (x : 𝕜) : 1 + c * (a + b * x) = 1 + a * c + b * c * x := by ring
  have he2 (x : 𝕜) : 1 + -(c * (a + b * x)) = 1 + (-(a * c)) + (-(b * c * x)) := by ring
  simp only [he1, he2, show 2 * (n * 2⁻¹) = n by ring] at hae
  have hm := hbb.mono fun x h => (hae x h).1
  have hq := hbb.mono fun x h => (hae x h).2.1
  have hw : ∀ᶠ x in 𝓝 t, ¬P.pow (1 + (-(a * c)) + (-(b * c * x))) (n * 2⁻¹) = 0 ∨
      P.powDefined (P.pow (1 + (-(a * c)) + (-(b * c * x))) (n * 2⁻¹)) (-1) :=
    hq.mono fun x h => Or.inl (al.ne_zero _ _ h)
  have hr := (hae t hbb.self_of_nhds).2.2
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rw [hr]
  ring

theorem rule43_nondegenerate_fractional_real : rule43_nondegenerate.HoldsF .real :=
  weightedAtanhExpGuarded_holdsF Interp.real PowerExt.real PowerCalc.real _root_.OSR.Rubi.Section7.ArtanhExp.real
    InvCalc.real PowerAlg.real

omit [CharZero 𝕜] in
/-- 7.3.6 #43: rewriting as another integral. -/
theorem expFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule43_constant.conditions
      rule43_constant.body rule43_constant.result
      rule43_constant.integrals := by
  intro env hcs t hF
  simp [rule43_constant, Toolkit.Statements.expTerm, Toolkit.Statements.onePower,
    Toolkit.Statements.linearParts_affine, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hb00 : b = 0 := by tauto
  simp only [hb00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbc := hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb h1
  have hex0 := fc.exp_ne (n * I.fn Op1.arctanh (c * a))
  generalize I.exp (n * I.fn Op1.arctanh (c * a)) = ex1 at *
  generalize I.fn Op1.arctanh (c * a) = z1 at *
  generalize P.pow (d + e * t) m = W1 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp

theorem rule43_constant_fractional_real : rule43_constant.HoldsF .real :=
  expFactor_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule43_constant_fractional_complex : rule43_constant.HoldsF .complex :=
  expFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- Release 7.3.6 #44 fails at `d = u = 1`, `a = b = c = e = n = p = 0` and `x = 1`: the
integrand contains `x ^ 0`, which is defined, while the result contains `0 ^ 0`, which is not. -/
theorem rule44_nondegenerate_fractional_counterexample_real : ¬rule44_nondegenerate.HoldsF .real :=
  by
  intro h
  let env : String → ℝ := fun s => if s = "d" ∨ s = "u" then 1 else 0
  have hp (u : ℝ) (hu : u ≠ 0) : PowerExt.real.powDefined u 0 :=
    Or.inr ⟨hu, 0, by simp⟩
  have e2 : PowerExt.real.pow 0 2 = 0 := by rw [PowerCalc.real.pow_two]; simp
  have hcs : ∀ c ∈ rule44_nondegenerate.conditions, CondF Interp.real PowerExt.real env c := by
    simp [rule44_nondegenerate, Toolkit.shiftedAtanh, Toolkit.constantDenom, Toolkit.coefficientGuard,
      CondF, DefinedF, evalF, env, e2]
  have hx0 : ∀ᶠ x in 𝓝 (1 : ℝ), x ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  have ha : Interp.real.fnDefined .arctanh 0 := by simp [Interp.real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) rule44_nondegenerate.body := by
    filter_upwards [hx0] with x h0
    simp [rule44_nondegenerate, Toolkit.shiftedAtanh, DefinedF, evalF, env, Function.update, hp x
      h0, ha]
  have hI := (((h env hcs 1 hF).2 (fun _ v => evalF Interp.real PowerExt.real
    (Function.update env "x" 1) Toolkit.shiftedAtanh.integrals.head!.2 * v) (by
      intro i hi
      obtain rfl := List.mem_singleton.1 hi
      exact hasDerivAt_const_mul _)).1).self_of_nhds
  simp [rule44_nondegenerate, Toolkit.shiftedAtanh, DefinedF, evalF, env, recEnv, e2] at hI
  rcases hI with h | ⟨h, -⟩
  · simp at h
  · exact h rfl

/-- Release 7.3.6 #44 fails over `ℂ` at `d = u = 1`, `a = b = c = e = n = p = 0` and `x = 1`: the
integrand contains `x ^ 0`, which is defined, while the result contains `0 ^ 0`, which is not. -/
theorem rule44_nondegenerate_fractional_counterexample_complex : ¬rule44_nondegenerate.HoldsF
  .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "d" ∨ s = "u" then 1 else 0
  have hp (u : ℂ) (hu : u ≠ 0) : PowerExt.complex.powDefined u 0 :=
    Or.inr ⟨hu, 0, by simp⟩
  have e2 : PowerExt.complex.pow 0 2 = 0 := by rw [PowerCalc.complex.pow_two]; simp
  have hcs : ∀ c ∈ rule44_nondegenerate.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule44_nondegenerate, Toolkit.shiftedAtanh, Toolkit.constantDenom, Toolkit.coefficientGuard,
      CondF, DefinedF, evalF, env, e2]
  have hx0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  have ha : Interp.complex.fnDefined .arctanh 0 := by simp [Interp.complex]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule44_nondegenerate.body := by
    filter_upwards [hx0] with x h0
    simp [rule44_nondegenerate, Toolkit.shiftedAtanh, DefinedF, evalF, env, Function.update, hp x
      h0, ha]
  have hI := (((h env hcs 1 hF).2 (fun _ v => evalF Interp.complex PowerExt.complex
    (Function.update env "x" 1) Toolkit.shiftedAtanh.integrals.head!.2 * v) (by
      intro i hi
      obtain rfl := List.mem_singleton.1 hi
      exact hasDerivAt_const_mul _)).1).self_of_nhds
  simp [rule44_nondegenerate, Toolkit.shiftedAtanh, DefinedF, evalF, env, recEnv, e2] at hI
  rcases hI with h | ⟨h, -⟩
  · simp at h
  · exact h rfl

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 7.3.6 #26: `(c + d x²)^p exp (n artanh (a x))` with `d = -a² c`. -/
theorem rule27_fractional_real : rule27.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule27.conditions
    rule27.body rule27.result
      rule27.integrals
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h1, h2⟩, hu⟩ := hF
  obtain ⟨hcd, hc, -, -, -⟩ := hcs
  have hc' : (∃ k : ℤ, p = k) ∨ 0 < c :=
    hc.imp (fun h => h.imp fun k h => (Interp.real.toInt?_eq _ _).1 h) id
  have hp := hu.mono fun x h => S7_3.pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  have c0 : c ≠ 0 := by
    have h := K.ne_zero _ _ h2.self_of_nhds
    exact left_ne_zero_of_mul h
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl (by rw [S7_3.sq_fac]; exact mul_pos h.1 h.2)⟩, hp.mono fun x h
    => Or.inl h.1⟩, fun Φ h => ⟨?_, ?_⟩⟩
  · exact hc'.elim (fun h => Or.inr ⟨c0, h⟩) Or.inl
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [S7_3.exp_artanh n s r, fac, mul_pw hc' (mul_pos s r), S7_3.sq_fac, Real.mul_rpow s.le r.le,
    Real.mul_rpow s.le r.le]
  have en : ∀ w : ℝ, 0 < w → w ^ n = w ^ (n * 2⁻¹) * w ^ (n * 2⁻¹) := fun w hw => by
    rw [← Real.rpow_add hw]
    congr 1
    ring
  rw [en _ s]
  have s1 := (Real.rpow_pos_of_pos s (n * 2⁻¹)).ne'
  have r1 := (Real.rpow_pos_of_pos r (n * 2⁻¹)).ne'
  simp only [Real.rpow_add s, Real.rpow_add r, Real.rpow_neg s.le, Real.rpow_neg r.le]
  generalize (1 + a * t) ^ (n * 2⁻¹) = A at *
  generalize (1 + -(a * t)) ^ (n * 2⁻¹) = B at *
  field_simp

/-- 7.3.6 #27: `(c + d x²)^p exp (n artanh (a x))` with `d = -a² c`. -/
theorem rule28_fractional_real : rule28.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule28.conditions
    rule28.body rule28.result
      rule28.integrals
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h1, h2⟩, hu⟩ := hF
  obtain ⟨hcd, hc, -, -, -⟩ := hcs
  have hc' : (∃ k : ℤ, p = k) ∨ 0 < c :=
    hc.imp (fun h => h.imp fun k h => (Interp.real.toInt?_eq _ _).1 h) id
  have hp := hu.mono fun x h => S7_3.pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  have c0 : c ≠ 0 := by
    have h := K.ne_zero _ _ h2.self_of_nhds
    exact left_ne_zero_of_mul h
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl (by rw [S7_3.sq_fac]; exact mul_pos h.1 h.2)⟩, hp.mono fun x h
    => Or.inl h.2, hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ⟨?_, ?_⟩⟩
  · exact hc'.elim (fun h => Or.inr ⟨c0, h⟩) Or.inl
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [S7_3.exp_artanh n s r, fac, mul_pw hc' (mul_pos s r), S7_3.sq_fac, Real.mul_rpow s.le r.le,
    Real.mul_rpow s.le r.le]
  have en : ∀ w : ℝ, 0 < w → w ^ n = w ^ (n * 2⁻¹) * w ^ (n * 2⁻¹) := fun w hw => by
    rw [← Real.rpow_add hw]
    congr 1
    ring
  rw [en _ r]
  have s1 := (Real.rpow_pos_of_pos s (n * 2⁻¹)).ne'
  have r1 := (Real.rpow_pos_of_pos r (n * 2⁻¹)).ne'
  simp only [Real.rpow_add s, Real.rpow_add r]
  generalize (1 + a * t) ^ (n * 2⁻¹) = A at *
  generalize (1 + -(a * t)) ^ (n * 2⁻¹) = B at *
  field_simp

/-- 7.3.6 #29: no point qualifies, since `c + d x² ≤ 0` and `p` is not an integer. -/
theorem rule30_fractional_real : rule30.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule30.conditions
    rule30.body rule30.result
      rule30.integrals
  intro env hcs t hF
  simp [rule30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h1, h2⟩, hu⟩ := hF
  exfalso
  obtain ⟨hcd, hni, hc, -, -⟩ := hcs
  have hp := hu.mono fun x h => S7_3.pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  obtain ⟨s, r⟩ := hp.self_of_nhds
  rcases h2.self_of_nhds with h | ⟨-, k, hk⟩
  · have hw := mul_pos s r
    rcases hc with hc | hc
    · exact absurd h (by nlinarith)
    · simp [← hc] at h
  · exact hni k ((Interp.real.toInt?_eq _ _).2 hk)

/-- 7.3.6 #30: no point qualifies, since `c + d x² ≤ 0` and `p` is not an integer. -/
theorem rule31_fractional_real : rule31.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule31.conditions
    rule31.body rule31.result
      rule31.integrals
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h1, h2⟩, hu⟩ := hF
  exfalso
  obtain ⟨hcd, hni, hc, -, -⟩ := hcs
  have hp := hu.mono fun x h => S7_3.pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  obtain ⟨s, r⟩ := hp.self_of_nhds
  rcases h2.self_of_nhds with h | ⟨-, k, hk⟩
  · have hw := mul_pos s r
    rcases hc with hc | hc
    · exact absurd h (by nlinarith)
    · simp [← hc] at h
  · exact hni k ((Interp.real.toInt?_eq _ _).2 hk)

/-- 7.3.6 #36: no point qualifies, since `c + d/x² < 0` and `p` is not an integer. -/
theorem rule37_fractional_real : rule37.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule37.conditions
    rule37.body rule37.result
      rule37.integrals
  intro env hcs t hF
  simp [rule37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h0, h1⟩, hu⟩ := hF
  exfalso
  obtain ⟨hcd, hni, -, hc⟩ := hcs
  have t2 : t ^ 2 ≠ 0 := h0.self_of_nhds.elim id fun h => h.elim (fun h => h.ne') fun h => h.1
  have h := h1.self_of_nhds.resolve_right fun h => h.2.elim fun k hk =>
    hni k ((Interp.real.toInt?_eq _ _).2 hk)
  have hu := hu.self_of_nhds
  have h2 : (a * t) ^ 2 < 1 := by nlinarith [hu.1, hu.2]
  have t3 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm t2)
  have h3 : 0 < c * t ^ 2 + d := by
    have := mul_pos h t3
    have e : (c + d * (t ^ 2)⁻¹) * t ^ 2 = c * t ^ 2 + d := by
      rw [add_mul, mul_assoc, inv_mul_cancel₀ t2, mul_one]
    rwa [e] at this
  have h4 : 0 ≤ a ^ 2 := sq_nonneg a
  have h5 : a ^ 2 * (c * t ^ 2 + d) = c * ((a * t) ^ 2 - 1) := by linear_combination hcd
  have h6 : c * ((a * t) ^ 2 - 1) < 0 := mul_neg_of_pos_of_neg hc (by linarith)
  have h7 := mul_nonneg h4 h3.le
  linarith

end

end OSR.Rubi.S7_3_6
