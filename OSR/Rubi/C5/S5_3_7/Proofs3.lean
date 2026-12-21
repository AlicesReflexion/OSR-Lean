module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.BinomialOpen
public import OSR.Handoff.Lp41HyperAngles
public import OSR.Handoff.ReauthRealDerivatives
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec122
public import OSR.Toolkit.LocalSimp.Lp41HyperProofs
public import OSR.Toolkit.LocalSimp.Lp41HyperSamples
public import OSR.Toolkit.Lp37InverseEmpty
public import OSR.Toolkit.Lp41HyperRules
public import OSR.Toolkit.Lp41HyperSamples
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SourceWitness

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_7

section
open OSR OSR.Calculus Filter Topology

/-- A real square cannot have the source rules' required value of minus one. -/
theorem impossibleSquare (env : String → ℝ)
    (h : (Cond.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2))
          (.int (-1))).Holds Interp.real env) : False := by
  norm_num [Cond.Holds, Defined, eval, Interp.real, Toolkit.lp37InverseEmpty_readTwo] at h
  nlinarith [sq_nonneg (env "c" - env "d")]

/-- Empty real guard: (c-d)² = -1. -/
theorem rule53_source_real : rule53_source.Holds .real := by
  intro env guards
  exact (impossibleSquare env (guards _ (by simp [rule53_source]))).elim

/-- Empty real guard: (c-d)² = -1. -/
theorem rule55_source_real : rule55_source.Holds .real := by
  intro env guards
  exact (impossibleSquare env (guards _ (by simp [rule55_source]))).elim

/-- Empty real guard: (c-d)² = -1. -/
theorem rule61_source_real : rule61_source.Holds .real := by
  intro env guards
  exact (impossibleSquare env (guards _ (by simp [rule61_source]))).elim

/-- Empty real guard: (c-d)² = -1. -/
theorem rule63_source_real : rule63_source.Holds .real := by
  intro env guards
  exact (impossibleSquare env (guards _ (by simp [rule63_source]))).elim

end

section
attribute [local simp] _root_.OSR.Toolkit.lp41HyperProofs_readMinus
open OSR OSR.Calculus Filter Topology

/-- `S5_3_7.rule52_nondegenerate`, stated through its shared definition. -/
def rule52_nondegenerate : CRule := Toolkit.weightedCotCothNondeg

theorem rule52_nondegenerate_real : rule52_nondegenerate.Holds .real := by
  show Toolkit.weightedCotCothNondeg.Holds .real
  change AntiderivRecHolds Interp.real "x" Toolkit.weightedCotCothNondeg.conditions Toolkit.weightedCotCothNondeg.body Toolkit.weightedCotCothNondeg.result Toolkit.weightedCotCothNondeg.integrals
  intro env guards t source
  have one := guards (.int (.var "m")) (by simp [Toolkit.weightedCotCothNondeg, rule52, Toolkit.lp41HyperRules_corrected])
  obtain ⟨_,m,hm⟩ := one
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq _ _).mp hm
  have isu : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have gp := guards (.gt (.var "m") (.int 0)) (by simp [Toolkit.weightedCotCothNondeg,rule52,Toolkit.lp41HyperRules_corrected])
  have gf := guards Toolkit.slopeGuard (by simp [Toolkit.weightedCotCothNondeg,rule52,Toolkit.lp41HyperRules_corrected])
  norm_num [Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real] at gp gf
  have hmpos : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hp : (0:ℤ) ≤ m+1 := by omega
  have mp : env "m"+1 ≠ 0 := by linarith
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [Toolkit.weightedCotCothNondeg,rule52,Toolkit.lp41HyperRules_corrected,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [Toolkit.weightedCotCothNondeg,rule52,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    grind
  · filter_upwards [source] with w hw
    norm_num [Toolkit.weightedCotCothNondeg,rule52,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hw ⊢
    all_goals grind
  · simp only [Toolkit.weightedCotCothNondeg,rule52,Toolkit.lp41HyperRules_corrected,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [Toolkit.weightedCotCothNondeg,rule52,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [Toolkit.weightedCotCothNondeg,rule52,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Defined,eval,recEnv,Interp.real,hm,isu] at ht
    have hang := ((OSR.Lp41HyperAngles.cotCoth (env "a"+env "b"*t))).comp t hphase
    have lin : HasDerivAt (fun w:ℝ => env "e"+env "f"*w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hp)).comp t lin
    have hex := (hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)
    have hres := hΦ.const_mul (env "b"*((env "m"+1)⁻¹*(env "f")⁻¹))
    apply (hex.add hres.neg).congr_deriv
    simp only [Function.comp_apply,add_sub_cancel_right,Int.cast_add,Int.cast_one,dbl]
    rw [← em]
    field_simp [gf,mp]
    all_goals ring

end

section
attribute [local simp] _root_.OSR.Toolkit.tanh_one _root_.OSR.Toolkit.sinh_one _root_.OSR.Toolkit.sin_at _root_.OSR.Toolkit.lp41HyperSamples_readTwo _root_.OSR.Toolkit.lp41HyperSamples_readOne _root_.OSR.Toolkit.lp41HyperSamples_readMinus _root_.OSR.Toolkit.coth_one _root_.OSR.Toolkit.cot_at _root_.OSR.Toolkit.cos_at
open OSR OSR.Calculus Filter Topology

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule52_counterexample_real : ¬ rule52.Holds .real := by
  apply Toolkit.badRec rule52 rfl (Toolkit.lp41HyperSamples_sample 1 0) 0
  · intro i hi
    simp only [rule52, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · norm_num [rule52, Cond.Holds, Defined, eval, Interp.real, Toolkit.lp41HyperSamples_sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [rule52, Defined, eval, Interp.real, Toolkit.lp41HyperSamples_sample]
  · intro Φ
    norm_num [rule52, Defined, eval, recEnv, Interp.real, Toolkit.lp41HyperSamples_sample]

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

theorem coth_angle (z : ℝ) (hz : Real.sinh z ≠ 0) :
    HasDerivAt (fun w => Real.arctan (Fn.coth w)) (-Fn.sech (2*z)) z := by
  have hd := (RealDerivatives.coth_strict hz).hasDerivAt
  apply ((Real.hasDerivAt_arctan _).comp z hd).congr_deriv
  rw [Fn.coth, Fn.sech, Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos z).ne'
  have hh : Real.cosh z ^ 2 + Real.sinh z ^ 2 ≠ 0 := by positivity
  field_simp [hc, hz, hh]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_5_3_7_r49 with non-degeneracy conditions (numerically checked) -/
def rule51_nondegenerate : CRule where
  id := "integration.rubi_5_3_7_r49_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9716
  description := "RUBI 5.3.7 #49"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:49" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#49"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

theorem rule51_nondegenerate_real : rule51_nondegenerate.Holds .real := by
  apply openDerivative rule51_nondegenerate.body (explicitPart rule51_nondegenerate.result)
    (rule51_nondegenerate.integrals[0]!).2 (coefficient rule51_nondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  have hg := hc _ (show rule51_nondegenerate.conditions[0]! ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate])
  obtain ⟨_, m, hm⟩ := hg
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq _ _).mp hm
  have isu : intValue? (env "m"+1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have gp := hc _ (show rule51_nondegenerate.conditions[1]! ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate])
  have gd := hc _ (show rule51_nondegenerate.conditions[2]! ∈ rule51_nondegenerate.conditions by simp [rule51_nondegenerate])
  norm_num [rule51_nondegenerate, Cond.Holds, eval, Defined, Interp.real] at gp gd
  have hmp : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hmpos : 0 ≤ m+1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rule51_nondegenerate, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu]; tauto
  · filter_upwards [hF] with v hv
    norm_num [rule51_nondegenerate, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu] at hv ⊢
    grind
  · have hphase := ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
    have hlin := ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hz := hF.self_of_nhds
    norm_num [rule51_nondegenerate, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu] at hz
    have hs : Real.sinh (env "a"+env "b"*t) ≠ 0 := by simpa using hz.2
    have hang := (coth_angle (env "a"+env "b"*t) hs).comp t hphase
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hmpos)).comp t hlin
    norm_num [rule51_nondegenerate, coefficient, explicitPart, Defined, eval, Interp.real, hm, im1, isu]
    apply ((hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)).congr_deriv
    simp only [Function.comp_apply, id_eq, add_sub_cancel_right, Int.cast_add, Int.cast_one, mul_one]
    rw [← em]
    rw [show 2*(env "a"+env "b"*t) = 2*env "a"+2*env "b"*t by ring]
    field_simp [gd.1, gd.2]; ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, m = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi537r49_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule51_counterexample_real : ¬ rule51.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule51.conditions rule51.body rule51.result rule51.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [rule51, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule51, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule51.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule51, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule51, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg, recEnv] at h <;> norm_num at h

end

end OSR.Rubi.S5_3_7
